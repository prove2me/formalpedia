-- Prove2me | Theorems.hex_34.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_vEval_intNum_66b9a64fc59f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_vEval_intNum_66b9a64fc59f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:21.988478+00:00
-- url     : https://prove2.me/theorems/34c4bedb-5a85-5934-bc4d-34e3caa6ca51
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence v Eval int Num 66b9a64fc59f: P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence v Eval int Num
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence v Eval int Num 66b9a64fc59f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence v Eval int Num 66b9a64fc59f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPlainValueIndep.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPlainValueIndep.lean#L19-L38

import Mathlib
import Definitions.hex_71.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerAlt
import Definitions.hex_37.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreExtra
import Definitions.hex_55.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_TwoExpansionsExample
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_78.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionKoszul
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_99.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagPlainValueIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagPlainValueIndependence

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_vEval_intNum_66b9a64fc59f {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Fintype K]
    [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] (I : ReciprocityTheory.ChartRestriction.G.AI.I1.IFamily (IsLocalRing.ResidueField O) ι)
    (hI : ReciprocityTheory.ChartRestriction.G.AI.I1.IsFieldIntersection I) (d : ℕ) {m : ℕ} (deg : Fin m → K → ℤ)
    (H : MvPolynomial (Fin m) ℤ) (Z : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRingOver O ι) →₀ ℤ)
    (hZ : ∀ W, Z W ≠ 0 → ReciprocityTheory.ChartRestriction.G.AI.I1.IsProjVarF (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.redIdeal O W) d) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.vEval O (fun W => IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W d deg H) Z =
      IndefiniteRowSideFullHecke.NumbersDVR.Bundles.vEval O
        (fun W => IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum (fun V _ bs => intNum (IsLocalRing.ResidueField O) V bs)
          W d deg H) Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagPlainValueIndependence».«vEval_intNum» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_vEval_intNum_66b9a64fc59f
