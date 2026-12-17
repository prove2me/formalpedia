-- Prove2me | solution 1 for GlobalTheory.HalfGlue.inv_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:43:47.153189+00:00
-- url     : https://prove2.me/submissions/00ebb8e9-7d11-4ee0-ab68-1cd8831090cc

import Mathlib
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Theorems.hex_93.hex_d3.Thm_GlobalTheory_HalfGlue_lt_one_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfGlue
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ x, x ∈ O ↔ w x ≤ 1)
include hO
namespace GlobalTheory.HalfGlue
theorem _root_.solution {r s : O} {t : K} (hrs : IsLocalRing.residue O r * IsLocalRing.residue O s = 1)
    (hrt : w ((r : K) - t) < 1) : w ((s : K) - t⁻¹) < 1 := by
  have ht : t ∈ O := by
    have : t = r - (r - t) := by ring
    rw [this]
    exact sub_mem r.2 ((hO _).2 hrt.le)
  lift t to O using ht
  have h1 : IsLocalRing.residue O (r - t) = 0 := (lt_one_iff w O hO (r - t)).1 hrt
  rw [map_sub, sub_eq_zero] at h1
  have h2 : ¬ w (t : K) < 1 := by
    rw [lt_one_iff w O hO t, ← h1]
    exact left_ne_zero_of_mul_eq_one hrs
  have hwt1 : w (t : K) = 1 := le_antisymm ((hO _).1 t.2) (not_lt.1 h2)
  have ht0 : (t : K) ≠ 0 := fun e => by rw [e, map_zero] at hwt1; exact zero_ne_one hwt1
  have hst : w ((s * t - 1 : O) : K) < 1 := by
    rw [lt_one_iff w O hO, map_sub, map_mul, map_one, ← h1, mul_comm, hrs, sub_self]
  have e : (s : K) - (t : K)⁻¹ = (t : K)⁻¹ * ((s * t - 1 : O) : K) := by
    push_cast
    field_simp
  rw [e, map_mul, map_inv₀, hwt1, inv_one, one_mul]
  exact hst
end GlobalTheory.HalfGlue
