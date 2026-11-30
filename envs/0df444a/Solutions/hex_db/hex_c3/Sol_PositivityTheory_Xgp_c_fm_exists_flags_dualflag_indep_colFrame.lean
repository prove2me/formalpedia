-- Prove2me | solution 1 for PositivityTheory.Xgp.c_fm_exists_flags_dualflag.indep_colFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:02:49.066889+00:00
-- url     : https://prove2.me/submissions/72a45256-b9b8-4c75-8fab-fce4861f7343

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
import Theorems.hex_2f.hex_31.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_sum_colFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_dualflag
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}
namespace PositivityTheory.Xgp.c_fm_exists_flags_dualflag
theorem _root_.solution {c : Fin r → M} (hc : LinearIndependent G c) {F : Matrix (Fin r) (Fin r) G}
    (h : IsUnit F.det) : LinearIndependent G (colFrame c F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [sum_colFrame] at hg
  have h1 : F *ᵥ g = 0 := by
    funext a
    exact Fintype.linearIndependent_iff.mp hc _ hg a
  have h2 : g = F⁻¹ *ᵥ (F *ᵥ g) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
  intro i
  rw [h2, h1]
  simp
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
