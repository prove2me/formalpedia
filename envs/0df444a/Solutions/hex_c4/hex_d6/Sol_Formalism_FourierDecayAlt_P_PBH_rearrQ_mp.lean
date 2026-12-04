-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.rearrQ_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:43:43.962221+00:00
-- url     : https://prove2.me/submissions/8546b5fc-3be7-45eb-840a-14f0378626c1

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
private theorem measurePreserving_prod_map {α β γ δ : Type*} {mα : MeasureSpace α} {mβ : MeasureSpace β} {mγ : MeasureSpace γ}
    {mδ : MeasureSpace δ} {f : α → β} {g : γ → δ}
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume)
    [SFinite (volume : Measure α)] [SFinite (volume : Measure γ)] :
    MeasurePreserving (Prod.map f g) (volume : Measure (α × γ)) (volume : Measure (β × δ)) :=
  hf.prod hg
private theorem measurePreserving_prod_swap {α β : Type*} {mα : MeasureSpace α} {mβ : MeasureSpace β}
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] :
    MeasurePreserving (Prod.swap : α × β → β × α) volume volume :=
  Measure.measurePreserving_swap
private theorem measurePreserving_prod_assoc {α β γ : Type*} {mα : MeasureSpace α} {mβ : MeasureSpace β} {mγ : MeasureSpace γ}
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] [SFinite (volume : Measure γ)] :
    MeasurePreserving (fun p : (α × β) × γ => (p.1.1, (p.1.2, p.2))) volume volume :=
  measurePreserving_prodAssoc volume volume volume
private theorem measurePreserving_prod_assoc_symm {α β γ : Type*} {mα : MeasureSpace α} {mβ : MeasureSpace β} {mγ : MeasureSpace γ}
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] [SFinite (volume : Measure γ)] :
    MeasurePreserving (fun p : α × (β × γ) => ((p.1, p.2.1), p.2.2)) volume volume :=
  MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume)
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
end
end

set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : MeasurePreserving (rearrQ (k := k) (j := j) (ρ := ρ)) volume volume := by
  haveI a0_ : SFinite (volume : Measure (ℝ)) := inferInstance
  haveI a1_ : SFinite (volume : Measure (ℂ)) := inferInstance
  haveI a2_ : SFinite (volume : Measure (Fin j → ℂ)) := inferInstance
  haveI a3_ : SFinite (volume : Measure (Fin j → ℝ)) := inferInstance
  haveI a4_ : SFinite (volume : Measure (G.UT j → ℂ)) := inferInstance
  haveI a5_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → ℂ)) := inferInstance
  haveI a6_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → Fin j → ℂ)) := inferInstance
  haveI a7_ : SFinite (volume : Measure (Fin (2 * (1 + ρ) + k + 1) → Fin j → ℂ)) := inferInstance
  haveI a8_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → Fin 1 → ℂ)) := inferInstance
  haveI a9_ : SFinite (volume : Measure (G.UT 1 → ℂ)) := inferInstance
  haveI a10_ : SFinite (volume : Measure (Fin 1 → ℝ)) := inferInstance
  haveI a11_ : SFinite (volume : Measure (Fin 1 → Fin j → ℂ)) := inferInstance
  haveI a12_ : SFinite (volume : Measure (G.UT (j + 1) → ℂ)) := inferInstance
  haveI a13_ : SFinite (volume : Measure (Fin (j + 1) → ℝ)) := inferInstance
  haveI a14_ : SFinite (volume : Measure (Fin (2 * ρ + k + 1) → Fin (j + 1) → ℂ)) := inferInstance
  haveI hP : ∀ {α β : Type} [MeasureSpace α] [MeasureSpace β] [SFinite (volume : Measure α)]
      [SFinite (volume : Measure β)], SFinite (volume : Measure (α × β)) := fun {_ _} _ _ _ _ => inferInstance
  have g0 := (MeasurePreserving.id (volume : Measure (Bq k j ρ × Fq k j ρ)))
  have g1 := MeasurePreserving.comp (measurePreserving_prod_map measurePreserving_prod_assoc (MeasurePreserving.id _)) g0
  have g2 := MeasurePreserving.comp (measurePreserving_prod_map measurePreserving_prod_swap (MeasurePreserving.id _)) g1
  have g3 := MeasurePreserving.comp measurePreserving_prod_swap g2
  have g4 := MeasurePreserving.comp measurePreserving_prod_assoc_symm g3
  have g5 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map measurePreserving_prod_assoc (MeasurePreserving.id _)) (MeasurePreserving.id _)) g4
  have g6 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) measurePreserving_prod_assoc_symm) (MeasurePreserving.id _)) (MeasurePreserving.id _)) g5
  have g7 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map measurePreserving_prod_assoc_symm (MeasurePreserving.id _)) (MeasurePreserving.id _)) g6
  have g8 := MeasurePreserving.comp (measurePreserving_prod_map measurePreserving_prod_assoc (MeasurePreserving.id _)) g7
  have g9 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) measurePreserving_prod_assoc_symm) (MeasurePreserving.id _)) g8
  have g10 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) (measurePreserving_prod_map measurePreserving_prod_swap (MeasurePreserving.id _))) (MeasurePreserving.id _)) g9
  have g11 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) measurePreserving_prod_assoc) (MeasurePreserving.id _)) g10
  have g12 := MeasurePreserving.comp (measurePreserving_prod_map measurePreserving_prod_assoc (MeasurePreserving.id _)) g11
  have g13 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) measurePreserving_prod_assoc_symm) (MeasurePreserving.id _)) g12
  have g14 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) (measurePreserving_prod_map measurePreserving_prod_swap (MeasurePreserving.id _))) (MeasurePreserving.id _)) g13
  have g15 := MeasurePreserving.comp (measurePreserving_prod_map (measurePreserving_prod_map (MeasurePreserving.id _) measurePreserving_prod_assoc) (MeasurePreserving.id _)) g14
  have g16 := MeasurePreserving.comp (measurePreserving_prod_map measurePreserving_prod_assoc_symm (MeasurePreserving.id _)) g15
  exact g16
end Formalism.FourierDecayAlt.P.PBH
