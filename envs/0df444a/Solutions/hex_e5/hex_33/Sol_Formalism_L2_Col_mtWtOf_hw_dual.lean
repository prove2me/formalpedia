-- Prove2me | solution 1 for Formalism.L2.Col.mtWtOf_hw_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:35:50.072399+00:00
-- url     : https://prove2.me/submissions/f2444e02-4ad9-4bca-a5ce-6aba33798213

import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
import Theorems.hex_ab.hex_28.Thm_Formalism_L2_Col_mtWt_hw_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
namespace Formalism.L2.Col
theorem _root_.solution (h1 : HwFixedEx) (h2 : HwFixedLine) {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
    {ι : Type} [Fintype ι] (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
    (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ')) (lam : ι → DomWeight n) (τ : ι) (a : NG.AlgWt L n)
    (lam0 : Fin n → ℤ) (hd : (mtWtOf h1 h2 emb hinj hcm lam).IsDual a) (hw : a.HWAt (emb τ) lam0) : lam0 = (lam τ).w :=
  mtWt_hw_dual emb hinj hcm lam _ (tenIrr_of' h1 h2 (mtwConj emb) (mtwConj_injective emb hinj) (mtwConj_cm emb hcm) lam)
    τ a lam0 hd hw
end Formalism.L2.Col
