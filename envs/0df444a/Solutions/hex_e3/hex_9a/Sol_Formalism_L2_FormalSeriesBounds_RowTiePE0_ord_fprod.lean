-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.ord_fprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:02.148172+00:00
-- url     : https://prove2.me/submissions/dc37c97b-9792-4458-b6cf-7d3c32198d5d

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_a2.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_pow
import Theorems.hex_13.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_pow
import Theorems.hex_b6.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_ord_one_of_const
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
theorem _root_.solution {τ : Type} {a : σ → MvPowerSeries τ C} (ha : ∀ s, constantCoeff (a s) = 0) (d : σ →₀ ℕ) :
    Ord (Finsupp.degree d) (d.prod fun s e => a s ^ e) := by
  have hdeg : Finsupp.degree d = ∑ s ∈ d.support, d s := by
    first
    | rfl
    | simp [Finsupp.degree_apply]
    | simp [Finsupp.degree]
  rw [hdeg]
  simp only [Finsupp.prod]
  exact Ord.prod d.support (k := fun s => d s) (f := fun s => a s ^ d s)
    (fun s _ => by simpa only [one_mul] using (ord_one_of_const (ha s)).pow (d s))
end Formalism.L2.FormalSeriesBounds.RowTiePE0
