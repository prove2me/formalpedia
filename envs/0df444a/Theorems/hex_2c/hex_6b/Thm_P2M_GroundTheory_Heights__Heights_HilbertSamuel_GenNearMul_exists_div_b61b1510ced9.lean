-- Prove2me | Theorems.hex_2c.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_exists_div_b61b1510ced9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_exists_div_b61b1510ced9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:28.63787+00:00
-- url     : https://prove2.me/theorems/2c6bba89-91d1-5ab4-9c00-b4716b14a564
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul exists div b61b1510ced9: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul exists div b61b1510ced9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul exists div b61b1510ced9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul exists div b61b1510ced9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L278-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L278-L308

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_exists_div_b61b1510ced9 (hW : W ≤ Module.annihilator (MRingOver S ι) M) {𝓜 : (K → ℤ) → Submodule S M}
    (h𝓜 : KH.IsMGraded S ι 𝓜) {d n : K → ℤ} (I : ∀ k, Finset (ι k)) (P N : MRingOver S ι)
    (hP : P ∈ KH.cellMon S I) (hN : N ∈ KH.cellMon S I) (hPh : IsMultiHomog P fun k => (n k).toNat)
    (hNh : IsMultiHomog N fun k => (-n k).toNat) {x : LocalizedModule (KH.cellMon S I) M}
    (hx : x ∈ KH.locPart ι 𝓜 (KH.cellMon S I) (d + n)) :
    ∃ y ∈ KH.locPart ι 𝓜 (KH.cellMon S I) d,
      locMul _ hW (LocalizedModule.mk (Ideal.Quotient.mk W P) ⟨N, hN⟩) y = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«exists_div» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_exists_div_b61b1510ced9
