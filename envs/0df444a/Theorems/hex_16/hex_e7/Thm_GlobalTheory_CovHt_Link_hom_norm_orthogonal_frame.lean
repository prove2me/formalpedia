-- Prove2me | Theorems.hex_16.hex_e7.Thm_GlobalTheory_CovHt_Link_hom_norm_orthogonal_frame
-- name    : GlobalTheory.CovHt.Link.hom_norm_orthogonal_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T21:57:16.842509+00:00
-- url     : https://prove2.me/theorems/16e7af59-e5cc-56d8-a0c4-2b8f4b80cfda
-- title:
--   Link: hom norm orthogonal frame
-- statement:
--   The Link construction uses the hom norm orthogonal frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSq.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSq.lean#L17-L60

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphismOrthogonalPointStatement
import Definitions.hex_fe.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelationStatement
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPnHodgeLwEq
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDet
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_8f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSq
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open CategoryTheory AlgebraicGeometry GlobalTheory.ShFam.DeKeyTrue GlobalTheory.TrueGeo GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.Toroidal Formalism.L2.Geo
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.hom_norm_orthogonal_frame {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) {σ : κ.c.F →+* ℂ}
    (hσ : GoodEmb κ.c σ) {Z : Comp s.Xo κ.c} {G : WTZ D.host.E} {ξ : ℝ} {g : Rul s.Xo κ.c}
    (hg : rdU (unf s σ) g ∈ holSub (unf s σ).X (modelWt (unf s σ) G)) {z : Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame ((unf s σ).X k).Ψ N}
    (hz : z ∈ framesOn (unf s σ) Z) :
    ∃ xx : ((s.U σ).X z.1).dom, ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth ((s.U σ).X z.1) xx.1 ∧ LiesOn Z ((s.U σ).un z.1 xx) ∧
      homN (unf s σ) ξ G g z = lieFacZ S.Dw ξ G * ‖Formalism.L2.PjFree.toC (evR s.Xo κ.c g ((s.U σ).un z.1 xx))‖ := by sorry
