-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Dict.Br.locBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:44.316084+00:00
-- url     : https://prove2.me/submissions/e6cd759c-470c-496c-b1fe-f973e7bc3d17

import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_GlobalRationalGL_EStar
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_7e.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_GlobalRationalGL_IntegralConjugation_LocBase
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_90.hex_37.Thm_GlobalTheory_SelfDualGenus_finite_residueField_adicCompletionIntegers
import Theorems.hex_06.hex_4c.Thm_GlobalTheory_SelfDualGenus_isAdicComplete_adicCompletionIntegers
import Theorems.hex_99.hex_df.Thm_GlobalTheory_SelfDualGenus_isUnit_algebraMap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil Formalism.BasicNotions Matrix
open UpperTheory.V UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict UpperTheory.V.Z.Sym.Dict.Br UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
open UpperTheory.V.W (Plc Lp)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.Dict.Br
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (v : Pl F), IsFractionRing (Ov v) (Kv v) ∧ IsAdicComplete (IsLocalRing.maximalIdeal (Ov v)) (Ov v) ∧ Finite (IsLocalRing.ResidueField (Ov v)) ∧ ((2 : 𝓞 F) ∉ v.asIdeal → IsUnit (2 : Ov v)) := by
  intro F _ _ v
  refine ⟨inferInstance, GlobalTheory.SelfDualGenus.isAdicComplete_adicCompletionIntegers v,
    GlobalTheory.SelfDualGenus.finite_residueField_adicCompletionIntegers v, fun h => ?_⟩
  have := (GlobalTheory.SelfDualGenus.isUnit_algebraMap_iff v (2 : 𝓞 F)).2 h
  rwa [map_ofNat] at this
end UpperTheory.V.Z.Sym.Dict.Br
