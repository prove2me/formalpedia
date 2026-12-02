-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.chain_valP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:46.547215+00:00
-- url     : https://prove2.me/submissions/e03eceab-3f0b-4158-ba84-1ffb73cc08c2

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_CompanionTheory_FKum_chain_val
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
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
variable {D : LineData M.X} {D' : LineData (gb M)} {π : D'.Y ⟶ D.Y} {G : C ⥤ El M.P}
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution (H : RIn l) (r : Roots l) (G : C ⥤ El M.P) (n : ℕ) {c₁ c₂ : C} (ψ : c₁ ⟶ c₂)
    (a : ((Ao G c₁).A)ˣ) (b c : ((Ao G c₂).A)ˣ) :
    Units.map ((probe H r (G ⋙ CategoryOfElements.π _) n).S.map ψ).unop.appTop.hom.toMonoidHom (tuP H r G n c₁ a) *
      tuP H r G n c₂ b * (tuP H r G n c₂ c)⁻¹ = tuP H r G n c₂ (chU G ψ a b c) :=
  chain_val G ψ a b c
end GlobalTheory.CompanionTheory.FKum
