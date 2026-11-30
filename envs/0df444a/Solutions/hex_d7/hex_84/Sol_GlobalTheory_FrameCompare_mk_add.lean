-- Prove2me | solution 1 for GlobalTheory.FrameCompare.mk_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:49:12.666436+00:00
-- url     : https://prove2.me/submissions/754605f2-8bf1-4894-8213-2f408b5a9d00

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_93.hex_96.Thm_GlobalTheory_FrameBiextId_mk_psIn
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {S : Type} [CommRing S] {d : ℕ}
attribute [local semireducible] castGen

namespace GlobalTheory.FrameCompare
theorem _root_.solution {n : ℕ} (m : ℕ) (F : Fin d → PS S 2 d) (k k' : Fin n) (i : Fin d) :
    (Ideal.Quotient.mk _ (psIn d m ![k, k'] (F i)) : Jet S (Fin n × Fin d) m) =
      psJet m (Germ.addOf F (pt S d k) (pt S d k') i) :=
  (mk_psIn m _ _).trans (congrArg (psJet m) ((sb_apply _ _).trans
    (congrArg (ev · (F i)) (funext fun l => by fin_cases l <;> rfl))))
end GlobalTheory.FrameCompare
