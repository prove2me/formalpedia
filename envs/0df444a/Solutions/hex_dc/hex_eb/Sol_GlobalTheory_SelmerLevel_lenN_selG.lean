-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.lenN_selG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:36.0435+00:00
-- url     : https://prove2.me/submissions/66a7f10e-9472-47c2-ad04-26849e6e6642

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_9d.hex_13.Thm_GlobalTheory_SelmerLevel_Comp_compat_span
import Theorems.hex_bc.hex_fd.Thm_GlobalTheory_SelmerLevel_divComp_equiv
import Theorems.hex_c4.hex_1b.Thm_GlobalTheory_SelmerLevel_fracClasses_eq
import Theorems.hex_93.hex_23.Thm_GlobalTheory_SelmerLevel_exists_unit_repr_one
import Theorems.hex_71.hex_df.Thm_GlobalTheory_SelmerLevel_lenN_eq
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_SelmerLevel_compat_selAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
open Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.GaloisCohomology
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
namespace GlobalTheory.SelmerLevel
theorem _root_.solution {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [Module.Finite O O']
    (φ : X.O0 i →+* O) (hφ : Function.Injective φ) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (l : ℕ) :
    lenN O' l (selG bkP i s ((algebraMap O O').comp φ) Q) = lenN O l (selG bkP i s φ Q) := by
  let b := Module.Free.chooseBasis O O'
  have he := divComp_equiv b φ (X.rhoS i s) (chiS i s)
  refine lenN_eq (b := b) (Comp.Compat.sub (S := (divComp b D.R.r).h1 he) ?_) l
  refine compat_selAll _ he _ _ _ _ _ fun v h1 => ?_
  have hv : v ∈ placesOver D.host.E (X.l i) := h1
  unfold bkG
  rw [dif_pos hv, dif_pos hv, fracClasses_eq b φ hφ
    ((twRep φ (X.rhoS i s) (chiS i s) 1).comp (DecV N v).subtype)
    ((twRep ((algebraMap O O').comp φ) (X.rhoS i s) (chiS i s) 1).comp (DecV N v).subtype)
    (fun a g m => he a g.1 m) (exists_unit_repr_one b) _ _ ?_]
  · exact Comp.compat_span _ _
  · exact fun _ _ _ _ _ h => h.1
end GlobalTheory.SelmerLevel
