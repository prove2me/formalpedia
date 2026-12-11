-- Prove2me | solution 1 for GlobalTheory.RefSum.ThetaExp.thA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:57.051926+00:00
-- url     : https://prove2.me/submissions/36acd67b-3667-4f88-8006-d4b118559704

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_aa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExponentsBigSmallFactorBounds
import Theorems.hex_b5.hex_0c.Thm_GlobalTheory_RefSum_ThetaExp_thA_big
import Theorems.hex_49.hex_38.Thm_GlobalTheory_RefSum_ThetaExp_thA_small
import Theorems.hex_c4.hex_30.Thm_GlobalTheory_RefSum_ThetaExp_thA_out
import Theorems.hex_75.hex_9b.Thm_GlobalTheory_RefSum_ThetaExp_psi_or_conj
import Theorems.hex_f5.hex_16.Thm_GlobalTheory_RefSum_ThetaExp_mult_psi
import Theorems.hex_0b.hex_ed.Thm_GlobalTheory_RefSum_ThetaExp_mult_conj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
open GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification (IsBig IsSpread IsSmall sumSmallSpread)
open GlobalTheory.AllWt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.ThetaExp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
open Classical
namespace GlobalTheory.RefSum.ThetaExp
theorem _root_.solution (u : Weight Dw) (n B : ℕ) (hB : ∀ τ i, |u τ i| ≤ B) (hp : 0 < Dw.p) (x : (E →+* ℂ) × ℕ) :
    thA Dw u n x ≤ 2 * B + 1 := by
  obtain ⟨τ, i⟩ := x
  by_cases hm : Dw.mult τ ≤ i
  · rw [thA_out u n τ i hm]; omega
  rcases psi_or_conj (H := H) τ with ⟨τ', rfl⟩ | ⟨τ', rfl⟩
  · rw [mult_psi] at hm
    rw [thA_big u n τ' i (by omega), Int.toNat_le]
    have h1 := abs_le.1 (hB τ' ⟨i, by omega⟩)
    have h2 := abs_le.1 (hB τ' ⟨Dw.p - 1, by omega⟩)
    push_cast; linarith
  · rw [mult_conj] at hm
    rw [thA_small u n τ' i (by omega) hp, Int.toNat_le]
    have h1 := abs_le.1 (hB τ' ⟨Dw.p + (Dw.q - 1 - i), by omega⟩)
    have h2 := abs_le.1 (hB τ' ⟨Dw.p - 1, by omega⟩)
    omega
end GlobalTheory.RefSum.ThetaExp
