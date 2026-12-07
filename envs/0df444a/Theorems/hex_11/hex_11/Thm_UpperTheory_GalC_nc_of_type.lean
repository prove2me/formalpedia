-- Prove2me | Theorems.hex_11.hex_11.Thm_UpperTheory_GalC_nc_of_type
-- name    : UpperTheory.GalC.nc_of_type
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:39.867008+00:00
-- url     : https://prove2.me/theorems/1111d8bd-95e6-5593-8aec-4173acfdfc32
-- title:
--   Gal C: nc of type
-- statement:
--   The Gal C construction uses the nc of type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ExistsUnitOneAddGenerator.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ExistsUnitOneAddGenerator.lean#L143-L150

import Definitions.hex_54.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_RhoBar
import Definitions.hex_31.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointConditionOfEigenCentralSeries
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeLocus
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_31.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroOfHyp
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
import Definitions.hex_26.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExistsUnitOneAddGenerator
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Polynomial
open Formalism.MainNotions.N.PlaceLabelTeichmuller
open UpperTheory UpperTheory.GalC
attribute [local instance] GlobalTheory.PassOp.factGk GlobalTheory.PassOp.neZeroGk

theorem UpperTheory.GalC.nc_of_type (D : D7) (Q : PairedCharacterCondition.Pend D) (hDZ : PairedCharacterCondition.admDZ Q) (h1 : SumRepresentations.adm1 D) (h0 : SumRepresentations.tie0 D) (i : D.nd.Loc) (PI : D.naut.AV i)
    {s : ∀ k, D.nd.PlG k → (ZMod (D.host.g k))[X]} (hg : D.ntypes.goodTuple s)
    (hs : ∀ k v, ∃ τ ∈ Q.kty i PI k v, (Q.lz k).lab τ = s k v) (k : Fin 2) (w : PlE D.host)
    (hw : w ∈ placesOver D.host.E (D.host.g k)) : UpperTheory.GalS.Nc D.nd D.naut (D.naut.locV i PI w) := by sorry
