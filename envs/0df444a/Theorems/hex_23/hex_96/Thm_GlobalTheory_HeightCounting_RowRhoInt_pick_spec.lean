-- Prove2me | Theorems.hex_23.hex_96.Thm_GlobalTheory_HeightCounting_RowRhoInt_pick_spec
-- name    : GlobalTheory.HeightCounting.RowRhoInt.pick_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:40.008865+00:00
-- url     : https://prove2.me/theorems/2396c62b-9894-5b74-8982-b9ffeeaf037f
-- title:
--   Row Rho Int: pick spec
-- statement:
--   The Row Rho Int construction uses the pick spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGaloisRepFamilyBounded.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGaloisRepFamilyBounded.lean#L179-L188

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_a4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyFinOne
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_8e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisRepOfCuspidalStatement
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinExtConjIntOfStatement
import Definitions.hex_ee.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisRepFamilyBounded
import Theorems.hex_fa.hex_e3.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_pick_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.RowRhoInt
variable (hA : GlobalTheory.Published.GlobalArtinReciprocity) (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE)
  (hG : GalEx D) (hR : RowCusp D A.row) (hC : GlobalTheory.RowTie.ChebSplit D.nd)

theorem GlobalTheory.HeightCounting.RowRhoInt.pick_spec (l : ℕ) [Fact l.Prime] (j : ↥D.LL0 →+* PadicAlgCl l) (σ : D.what₂.FT) (h : GoodOcc D σ) :
    Continuous (fun g => ((pickRho hA D cf jE A hG hR hC l j σ g : GL (Fin D.R.r) (PadicAlgCl l)) :
      Matrix (Fin D.R.r) (Fin D.R.r) (PadicAlgCl l))) ∧
    (∀ g i k, ((pickRho hA D cf jE A hG hR hC l j σ g : GL (Fin D.R.r) (PadicAlgCl l)) :
      Matrix (Fin D.R.r) (Fin D.R.r) (PadicAlgCl l)) i k ∈ Formalism.L2.TwC.intOf l (pickL hA D cf jE A hG hR hC l j σ).1) ∧
    ∀ π : D.naut.CG D.R.r, D.naut.csd π → D.naut.ralg π → (∀ w, IsSplitPl D.host w → D.naut.locG π w = A.row.locR σ w) →
      ∀ ι : Qbar l ≃+* ℂ, (∀ x, ι (j x) = embLL0 D x) →
        IsRepOf D l ι (D.naut.tw π D.naut.etaTinv) ((1 - (D.R.nV : ℝ)) / 2) (pickRho hA D cf jE A hG hR hC l j σ) := by sorry
