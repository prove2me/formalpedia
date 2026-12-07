-- Prove2me | solution 1 for GlobalTheory.AdmDepthZero.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:11:43.20466+00:00
-- url     : https://prove2.me/submissions/12c57b85-9796-45c7-a745-4c1e35b32637

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_9f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimitiveCentralIdempotentEqSimpleRepIdempotentStatement
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroAdmissibleAllPendingData
import Theorems.hex_5b.hex_f7.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_idem_mul_eSer
import Theorems.hex_e2.hex_87.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_ktyTie_of_spec
import Theorems.hex_d7.hex_24.Thm_GlobalTheory_T_primitiveCentralIdempotent_eq_simpleRepIdempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
open GlobalTheory GlobalTheory.AdmDepthZero
namespace GlobalTheory.AdmDepthZero
theorem _root_.solution : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), PairedCharacterCondition.RT.AdmDepthZeroTypes (D := D) → PairedCharacterCondition.admDZ P := by
  intro D P h i k v PI τ hτ
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  intro hsq hu
  obtain ⟨ρ, hρ, he⟩ := GlobalTheory.T.primitiveCentralIdempotent_eq_simpleRepIdempotent (D.host.g k) D.R.r (P.lz k) τ
  have hO := PairedCharacterCondition.RT.ktyTie_of_spec P i PI k v τ hτ
  rw [he] at hO
  have hs : Formalism.IrreducibleCountingLemmas.TYPES.zIdem ρ * D.ntypes.eSer k ((P.lz k).lab τ) =
      Formalism.IrreducibleCountingLemmas.TYPES.zIdem ρ := by
    rw [← he]
    exact PairedCharacterCondition.RT.idem_mul_eSer P k τ
  exact h i k v PI ρ _ hρ hs hO hsq hu
end GlobalTheory.AdmDepthZero
