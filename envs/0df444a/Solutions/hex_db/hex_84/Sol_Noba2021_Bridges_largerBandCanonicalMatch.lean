-- Prove2me | solution 1 for Noba2021.Bridges.largerBandCanonicalMatch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:58.248435+00:00
-- url     : https://prove2.me/submissions/86b551e3-1edf-4a6f-9ac2-7eb9cf954d1d

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_36.hex_ff.Thm_Noba2021_Bridges_distinctContactWithoutMeasurablePath
import Theorems.hex_12.hex_df.Thm_Noba2021_Bridges_stieltjesRegulatorPairUnique
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem solution (y : ℝ → ℝ) (b : ℝ) (hy : PathHyp y b) (L R : StieltjesFunction ℝ)
    (hL0 : ∀ t < 0, L t = 0) (hR0 : ∀ t < 0, R t = 0)
    (hB : ∀ t, y t-L t+R t ∈ Icc 0 b)
    (hL : L.measure {t | y t-L t+R t < b} = 0)
    (hR : R.measure {t | 0 < y t-L t+R t} = 0) :
    (⇑L = Lst y b) ∧ (⇑R = Rst y b) := by
  obtain ⟨hb,U,V,hU,hV,hUμ,hVμ⟩ := Noba2021.Bridges.positiveWidthReflectionPath y b hy
  have hn := Noba2021.Bridges.negativeTimeRegulatorZero y b hy.neg
  have hU0 (t : ℝ) (ht : t < 0) : U t = 0 := by
    change (⇑U) t = 0
    rw [hU]
    exact (hn t ht).1
  have hV0 (t : ℝ) (ht : t < 0) : V t = 0 := by
    change (⇑V) t = 0
    rw [hV]
    exact (hn t ht).2
  have hs₁ := (Noba2021.Bridges.distinctContactWithoutMeasurablePath L.measure R.measure
    (fun t => y t-L t+R t) b hy.pos hB
    (Noba2021.Bridges.atomStieltjesBridge L hL0).2
    (Noba2021.Bridges.atomStieltjesBridge R hR0).2 hL hR).2.2
  have hs₂ := (Noba2021.Bridges.distinctContactWithoutMeasurablePath U.measure V.measure
    (fun t => y t-Lst y b t+Rst y b t) b hy.pos hb
    (Noba2021.Bridges.atomStieltjesBridge U hU0).2
    (Noba2021.Bridges.atomStieltjesBridge V hV0).2 hUμ hVμ).2.2
  have hb' : ∀ t, y t-U t+V t ∈ Icc 0 b := by simp_rw [hU,hV]; exact hb
  have hUμ' : U.measure {t | y t-U t+V t < b} = 0 := by simpa only [hU,hV] using hUμ
  have hVμ' : V.measure {t | 0 < y t-U t+V t} = 0 := by simpa only [hU,hV] using hVμ
  obtain ⟨he,hf⟩ := Noba2021.Bridges.stieltjesRegulatorPairUnique y b L R U V
    hL0 hR0 hU0 hV0 hB hb' hL hR hUμ' hVμ' hs₁ hs₂
  exact ⟨he.symm ▸ hU,hf.symm ▸ hV⟩
