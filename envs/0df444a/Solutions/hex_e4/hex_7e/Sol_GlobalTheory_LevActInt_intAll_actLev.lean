-- Prove2me | solution 1 for GlobalTheory.LevActInt.intAll_actLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:39.456175+00:00
-- url     : https://prove2.me/submissions/4eee57ee-eaf0-43fd-be51-1a7f195990e2

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspForms
import Theorems.hex_11.hex_89.Thm_GlobalTheory_LevActInt_fromTest_moved
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_67.hex_3a.Thm_Formalism_L2_Pj_evalAt_actL
import Theorems.hex_73.hex_53.Thm_Formalism_L2_Pj_frMap_trans_id
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_4e.hex_46.Thm_GlobalTheory_FormTies_LevelMove_integral_of_levR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.LevActInt
namespace GlobalTheory.LevActInt
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] (T : CoreJ D) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (i : Fin D.R.m) (lev : G → ((T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La) × ((T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La)), LawsJ T → ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c lev → ∀ g (f f' : Cu T κ i), (f' : T.R ((i : ℕ) + 1)) = actLev T.Q.c lev g (f : T.R ((i : ℕ) + 1)) → Formalism.IndefR.FWT.IntAll T κ f → Formalism.IndefR.FWT.IntAll T κ f' := by
  intro D G _ T κ i lev h hL g f f' hf hF
  have hj := inR (D := D) i
  have hnat := ((mem_cusp _ _ _ _ _ _).1 f.2).1.1
  rintro la ⟨_, ⟨⟨q, S, io, e, ho, y, hy, η, hη, rfl⟩, rfl⟩⟩
  let := io.toAlgebra
  have hmv := mvPt_spec hL.total g y.1
  let y' : IntFr (T.Q.Xo ((i : ℕ) + 1)) T.Q.c S io :=
    ⟨_, fromTest_moved hL g y.2.1,
      GlobalTheory.FormTies.LevelMove.integral_of_levR _ _ _ _ _ _ (lev g) S io y.1 _ hmv y.2.2⟩
  have h0 : 0 ≤ nval S.V e (evI y' f.1) := hF la ⟨_, ⟨PtV.mk la ho y' hy () trivial, rfl⟩⟩
  have e1 : evI y f'.1 = evI y' f.1 := by
    rw [hf]
    exact evalAt_actL hL (h.evalWD _ hj) frMap_trans_id g hnat y.1
  show 0 ≤ nval S.V e (evI y f'.1)
  rw [e1]
  exact h0
end GlobalTheory.LevActInt
