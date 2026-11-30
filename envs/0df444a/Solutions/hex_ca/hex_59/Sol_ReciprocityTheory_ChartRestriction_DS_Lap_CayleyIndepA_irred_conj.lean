-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.irred_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:14.681175+00:00
-- url     : https://prove2.me/submissions/7f8f1451-24ee-415e-acb9-b173573b16a3

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Theorems.hex_0c.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_uj_mul
import Theorems.hex_53.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_kset_uj
import Theorems.hex_41.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_conj_back

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ₁ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {a b : Matrix (Fin n) (Fin n) ℂ}
  (hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ₁)
  (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ Formalism.REAL.Kset ε) (hb : b ∈ Formalism.REAL.Kset ε)
include hab hba ha hb
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
theorem _root_.solution (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ₁) :
    Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) (fun g => σ₁ (b * g * a)) := by
  intro S hS hinv
  apply hirr S hS
  intro g hg v hv
  have hm : a * g * b ∈ Formalism.MainNotions.S.UJset ε := uj_mul (uj_mul (kset_uj ha) hg) (kset_uj hb)
  have h1 : σ₁ (b * (a * g * b) * a) v ∈ S := hinv (a * g * b) hm v hv
  rwa [conj_back hba] at h1
end ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
