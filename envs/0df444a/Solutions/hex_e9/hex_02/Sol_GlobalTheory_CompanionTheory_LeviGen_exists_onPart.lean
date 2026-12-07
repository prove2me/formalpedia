-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.exists_onPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:59.210975+00:00
-- url     : https://prove2.me/submissions/ea0fb705-90d7-4bcf-9ae2-c72f10336eaa

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_9f.hex_af.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_mul_inv
import Theorems.hex_fb.hex_ff.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_inv_mul
import Theorems.hex_1a.hex_85.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_unitary
import Theorems.hex_c0.hex_c5.Thm_GlobalTheory_CompanionTheory_LeviGen_comm_inv
import Theorems.hex_61.hex_a7.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_inv
import Theorems.hex_1a.hex_22.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_unitary
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_UpqTopology_mat_unitary
import Theorems.hex_dc.hex_39.Thm_GlobalTheory_VolPairExists_mat_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution (g : GAd σ J) {Q : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)} (hQ : Q * Q = Q)
    (hQJ : cT (sigR (AF F) σ) Q * adMat F J = adMat F J * Q)
    (hc : (matHom _ σ J g).1 * Q = Q * (matHom _ σ J g).1) :
    ∃ m : GAd σ J, (matHom _ σ J m).1 = onPart Q (matHom _ σ J g).1 ∧
      (matHom _ σ J m⁻¹).1 = onPart Q (matHom _ σ J g⁻¹).1 :=
  ⟨mkPt _ _ (onPart_inv hQ hc (mat_mul_inv g) (mat_inv_mul g))
    (onPart_inv hQ (comm_inv hc (mat_mul_inv g) (mat_inv_mul g)) (mat_inv_mul g) (mat_mul_inv g))
    (onPart_unitary hQ hQJ hc (mat_unitary g) (mat_mul_inv g) (mat_inv_mul g)), rfl, rfl⟩
end GlobalTheory.CompanionTheory.LeviGen
