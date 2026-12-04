-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.proj_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:29.17417+00:00
-- url     : https://prove2.me/submissions/9030250f-9b3a-4a9a-8764-be3ca5b47ab8

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_dc.hex_0a.Thm_GlobalTheory_St_G_ColLevel_embA_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
namespace GlobalTheory.St.G.ColLevel
theorem _root_.solution {c : ℕ} {p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I}
    (hΛ : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf)
    (himg : ∀ y, ∃ x, p y = embA X wt ιA x)
    (hpL : ∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf)
    {l : VA X.B.I} (hl : l ∈ X.B.I.Lf) :
    ∃ z ∈ hat D.host.F (Mq wt), embA X wt ιA z = (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p l := by
  obtain ⟨x, hx⟩ := himg l
  have e : embA X wt ιA ((c : D.host.E ⊗[D.host.F] Ad D.host.F) • x) =
      (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p l := by rw [embA_nat, hx]
  exact ⟨_, (hΛ _).2 (e ▸ hpL l hl), e⟩
end GlobalTheory.St.G.ColLevel
