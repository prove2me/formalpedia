-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.tu_of_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:07:08.490524+00:00
-- url     : https://prove2.me/submissions/28f38543-eb55-4743-8221-f30f90ef12fb

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_23.hex_47.Thm_GlobalTheory_CompanionTheory_FKum_tu_apply
import Theorems.hex_ba.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_FKum_to__hom_89d8bc8995fb
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution {X : Scheme.{0}} (D : LineData X) (B : PAlg l) (a b : Spec (CommRingCat.of B.U) ⟶ D.Y)
    (h : a ≫ D.f = b ≫ D.f) (w : B.A)
    (hw : B.sharp w = (Scheme.ΓSpecIso (CommRingCat.of B.U)).hom.hom (D.u a b h).val)
    (h' : (gU B ≫ a) ≫ D.f = (gU B ≫ b) ≫ D.f) :
    tu B w = (D.u (gU B ≫ a) (gU B ≫ b) h').val := by
  rw [D.nat (gU B) a b h, tu_apply, hw, ← toΓ_nat, toΓ_hom]
  rfl
end GlobalTheory.CompanionTheory.FKum
