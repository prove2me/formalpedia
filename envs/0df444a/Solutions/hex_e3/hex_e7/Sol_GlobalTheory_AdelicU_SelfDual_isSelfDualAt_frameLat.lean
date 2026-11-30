-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.isSelfDualAt_frameLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:26:53.418131+00:00
-- url     : https://prove2.me/submissions/3de5ca27-055b-450e-9b08-57d3bcdb334e

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_89.hex_3b.Thm_GlobalTheory_AdelicU_SelfDual_isSelfDualAt_frameLat_of_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (D : D7) (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    IsSelfDualAt D.sp.cm.sig V.gram (frameLat V) v := isSelfDualAt_frameLat_of_cm D.sp.cm V v
end GlobalTheory.AdelicU.SelfDual
