-- Prove2me | solution 1 for GlobalTheory.ReBase.prM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:19:00.734486+00:00
-- url     : https://prove2.me/submissions/e8604b36-efc2-497a-a964-3ff1795979b7

import Mathlib
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProductMap
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_ReBase_prM_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.ReBase
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] (e : R) (he : e * e = e) {M : Matrix ι ι A} {N : Matrix κ κ A}
    {D : Matrix ι κ A} (h : M * D = D * N) : prM e he ι M * D = D * prM e he κ N := by
  rw [prM_apply, prM_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, h, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.ReBase
