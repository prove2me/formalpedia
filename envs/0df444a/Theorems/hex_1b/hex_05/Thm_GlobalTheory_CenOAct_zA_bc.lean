-- Prove2me | Theorems.hex_1b.hex_05.Thm_GlobalTheory_CenOAct_zA_bc
-- name    : GlobalTheory.CenOAct.zA_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:44:25.256587+00:00
-- url     : https://prove2.me/theorems/1b051370-c1b9-5feb-8356-b9d311dfc144
-- title:
--   Cen OAct: z A bc
-- statement:
--   The Cen OAct construction uses the z A bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyGroupAlgebraCentreLatticeAction.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyGroupAlgebraCentreLatticeAction.lean#L176-L187

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonMapIntertwinesGroupAlgebraActionStatement
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentreStatement
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegralStatement
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddValuationNonnegRingOfIntegersNumberFieldStatement
import Definitions.hex_ee.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIntegralPreservesLocalisedLatticeImageStatement
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CenOAct
variable {D : D7}
variable {i : D.nd.Loc}
variable (S : Sec D i)
  (hL : ∀ z ∈ CenR D i, ∀ m : D.nd.Mt i, ∃ m' : D.nd.Mt i, J S m' = psi D i z (J S m))

theorem GlobalTheory.CenOAct.zA_bc (z : CenR D i) (v : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)) :
    S.Φ ((zA S hL z).baseChange (KK D.nd i) v) = psi D i z (S.Φ v) := by sorry
