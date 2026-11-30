-- Prove2me | solution 1 for GlobalTheory.SUAssemble.trunc_mem_SUAdelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:07:12.532978+00:00
-- url     : https://prove2.me/submissions/a1421119-33b6-49eb-bb36-10ecff74c3f8

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMemSUAdelic
import Theorems.hex_14.hex_a7.Thm_GlobalTheory_SUAssemble_idem_det
import Theorems.hex_2a.hex_f7.Thm_GlobalTheory_SUAssemble_mv_trunc
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUAssemble
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.SUAssemble
theorem _root_.solution (η : AF F) (hη : η * η = η) (g : Formalism.UG.UJ (σ : E →+* E) J)
    (hg : (g.1 : Matrix (Fin M) (Fin M) E).det = 1) : trunc σ J η hη g ∈ SUAdelic σ J := by
  rw [StrongApprox.mem_SUAdelic, mv_trunc]
  refine idem_det _ (by rw [← map_mul, hη]) _ ?_
  rw [rmat, ← RingHom.map_det, hg, map_one]
end GlobalTheory.SUAssemble
