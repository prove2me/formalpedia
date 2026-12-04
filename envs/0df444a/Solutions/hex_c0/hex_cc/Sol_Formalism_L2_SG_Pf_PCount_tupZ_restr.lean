-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.tupZ_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:32.183788+00:00
-- url     : https://prove2.me/submissions/a1e32b6c-f553-4c4d-90e6-35862bbfe952

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Theorems.hex_0e.hex_48.Thm_Formalism_L2_SG_Pf_PCount_isLo_of_uni
import Theorems.hex_d9.hex_ed.Thm_Formalism_L2_SG_Pf_PCount_isUp_of_uni
import Theorems.hex_a6.hex_14.Thm_Formalism_L2_SG_Pf_PCount_tupZ_eq_x0L_at
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_e8.hex_db.Thm_Formalism_L2_SG_Pf_AtPt_zhatOM_eq
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word) {w : Point D.host.E (D.R.rS + 1)}
    {Z : PairVal.MatR D} (hZ : AtMat w Z)
    (hgood : ∀ᶠ p in Filter.cofinite, (M p).split = none ∧
      (δ p ∈ 𝒪[(D.s.atP p).Fp] ∧ (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]) ∧
      ((D.s.atP p).ιE ((uP p : ℚ) : D.host.E) ∈ (D.s.atP p).O ∧
        (D.s.atP p).ιE (((uP p : ℚ) : D.host.E))⁻¹ ∈ (D.s.atP p).O))
    (hint : ∀ x : D.host.E, ∀ᶠ p in Filter.cofinite, (D.s.atP p).ιE x ∈ (D.s.atP p).O) :
    {p | tupZ M δ u u' Z p ≠ x0L M δ (D.mem u).A.T (D.mem u').A.T p w}.Finite := by
  obtain ⟨L, U, hL, hU, e⟩ := hZ
  have hL' := isLo_of_uni hL
  have hU' := isUp_of_uni hU
  have hZ' : Z * Sg D.host.E D.R.rS = L * ptMat w * U := by rw [← zhatOM_eq]; exact e
  have hE : ∀ᶠ p in Filter.cofinite, ∀ a b, (D.s.atP p).ιE (L a b) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE (U a b) ∈ (D.s.atP p).O ∧ (D.s.atP p).ιE (L⁻¹ a b) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE (U⁻¹ a b) ∈ (D.s.atP p).O := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    exact (hint _).and ((hint _).and ((hint _).and (hint _)))
  have hev : ∀ᶠ p in Filter.cofinite, tupZ M δ u u' Z p = x0L M δ (D.mem u).A.T (D.mem u').A.T p w := by
    filter_upwards [hgood, hE] with p hp he
    exact tupZ_eq_x0L_at hA u u' hL' hU' hZ' p hp.1 hp.2.1.1 hp.2.1.2 hp.2.2.1 hp.2.2.2 he
  exact Filter.eventually_cofinite.1 hev
end Formalism.L2.SG.Pf.PCount
