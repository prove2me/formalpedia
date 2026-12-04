-- Prove2me | solution 1 for GlobalTheory.EigTie.Model.not_sigTiedAt_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:01:20.320531+00:00
-- url     : https://prove2.me/submissions/61afbde5-5e6b-446e-bd1f-70b281b441e4

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
open GlobalTheory.EigTie.Model
open Formalism.MainNotions.BlochKatoReduction (scalGL)
variable (D)
variable {D}
namespace GlobalTheory.EigTie.Model
theorem _root_.solution {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {Y : NExp D.R D.host D.what₂ D.LL0 D.nd X} {i : X.Tw}
    [IsEmpty (X.Sig i)] {j : ℕ} (hj : j ∈ Finset.Icc 1 D.R.m) {b ev} (h : IsEigSys Y i j b ev) : ¬ SigTiedAt Y i :=
  fun H => let ⟨s, _⟩ := H.all j hj b ev h; isEmptyElim s
end GlobalTheory.EigTie.Model
