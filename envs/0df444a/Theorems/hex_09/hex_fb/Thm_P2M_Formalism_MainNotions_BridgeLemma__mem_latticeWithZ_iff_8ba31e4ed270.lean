-- Prove2me | Theorems.hex_09.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_latticeWithZ_iff_8ba31e4ed270
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_latticeWithZ_iff_8ba31e4ed270
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:53:49.829281+00:00
-- url     : https://prove2.me/theorems/09fb72da-4f92-5871-9286-664dd5b3fd93
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem lattice With Z iff 8ba31e4ed270: P2 M Formalism Main Notions Bridge Lemma  mem lattice With Z iff 8ba31e4ed270
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem lattice With Z iff 8ba31e4ed270 construction uses the P2 M Formalism Main Notions Bridge Lemma  mem lattice With Z iff 8ba31e4ed270 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L16-L20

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

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_latticeWithZ_iff_8ba31e4ed270 {T : D.host.E} (F : FlagG (VS D) D.R.rS T) (Λ : LatV D) (w : (D.sp.X 0).V) (c : D.host.E) :
    (w, c) ∈ latticeWithZ D F Λ ↔ D.sp.iXY 0 w + c • F.z ∈ Lsub Λ (lf D F) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mem_latticeWithZ_iff» := P2M_Formalism_MainNotions_BridgeLemma__mem_latticeWithZ_iff_8ba31e4ed270
