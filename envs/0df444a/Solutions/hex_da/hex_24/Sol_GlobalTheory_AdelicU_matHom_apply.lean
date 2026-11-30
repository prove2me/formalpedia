-- Prove2me | solution 1 for GlobalTheory.AdelicU.matHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:16:23.621125+00:00
-- url     : https://prove2.me/submissions/2420456f-7ee3-4c35-a2d0-5486af5ffba3

import Mathlib
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_2a.hex_33.Thm_GlobalTheory_AutFunCompare_continuous_extH
import Theorems.hex_c4.hex_4f.Thm_GlobalTheory_AutFunCompare_continuous_mapH
import Theorems.hex_bf.hex_6f.Thm_GlobalTheory_AutFunCompare_mapH_extH_self
import Theorems.hex_0b.hex_0f.Thm_GlobalTheory_AutFunCompare_mapH_extH_zero
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [TopologicalSpace R]
namespace GlobalTheory.AdelicU
theorem _root_.solution (g : HA R σ J) : matHom R σ J g = HA.mat R σ J g := rfl
end GlobalTheory.AdelicU
