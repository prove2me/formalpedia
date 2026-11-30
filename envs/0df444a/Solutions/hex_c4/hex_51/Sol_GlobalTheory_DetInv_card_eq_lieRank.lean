-- Prove2me | solution 1 for GlobalTheory.DetInv.card_eq_lieRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:52:32.943343+00:00
-- url     : https://prove2.me/submissions/25ff280a-9ff3-43dd-851b-edd3e179f39b

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {C : Type} [Field C] [Algebra O C]
  {ε : PreTilt O p} {h : ℕ} {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
namespace GlobalTheory.DetInv
theorem _root_.solution (hinj : Function.Injective (algebraMap O C)) (D : Datum ε h Λ)
    (τ : Λ →+* O) {a : ℕ} (x : Fin a → Fin h → C) (hx : IsBasisOf C (lieSub C D τ) x) :
    a = D.lieRank τ := by
  haveI : Nontrivial O := (algebraMap O C).domain_nontrivial
  have hincl : Function.Injective (incl C h : (Fin h → O) →ₗ[O] (Fin h → C)) := by
    intro u u' e
    funext i
    exact hinj (congrFun e i)
  have hliO : LinearIndependent O x := by
    refine hx.1.restrict_scalars ?_
    intro r s e
    apply hinj
    simpa [Algebra.algebraMap_eq_smul_one] using e
  have h1 : Module.finrank O (lieSub C D τ) = a := by
    rw [← hx.2, finrank_span_eq_card hliO, Fintype.card_fin]
  have h2 : Module.finrank O ↥(D.Lie ⊓ D.Tsub τ) = Module.finrank O (lieSub C D τ) :=
    (Submodule.equivMapOfInjective _ hincl _).finrank_eq
  unfold Datum.lieRank
  rw [h2, h1]
end GlobalTheory.DetInv
