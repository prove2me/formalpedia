-- Prove2me | Theorems.hex_31.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__lattice_classes_of_lift_transitivity_5615c742e823
-- name    : P2M_Formalism_MainNotions_BridgeLemma__lattice_classes_of_lift_transitivity_5615c742e823
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:01.19385+00:00
-- url     : https://prove2.me/theorems/310ce35d-9adc-5b2a-8337-00d2a06cb6fb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  lattice classes of lift transitivity 5615c742e823: P2 M Formalism Main Notions Bridge Lemma  lattice classes of lift transitivity 5615c742e823
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  lattice classes of lift transitivity 5615c742e823 construction uses the P2 M Formalism Main Notions Bridge Lemma  lattice classes of lift transitivity 5615c742e823 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L55-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L55-L96

import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)

theorem P2M_Formalism_MainNotions_BridgeLemma__lattice_classes_of_lift_transitivity_5615c742e823 (hL : LiftsConjugateUnderStabilizer D u) : LatticeClassesIff D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«lattice_classes_of_lift_transitivity» := P2M_Formalism_MainNotions_BridgeLemma__lattice_classes_of_lift_transitivity_5615c742e823
