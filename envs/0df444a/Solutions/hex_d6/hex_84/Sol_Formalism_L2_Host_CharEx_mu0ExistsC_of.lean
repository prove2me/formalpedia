-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.mu0ExistsC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:22:10.135779+00:00
-- url     : https://prove2.me/submissions/f67f8be4-7021-4b2a-b06e-e4c6b9b8a40b

import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_db.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdeleUnitsOpen
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Theorems.hex_c2.hex_87.Thm_Formalism_L2_Host_CharEx_isUnitAt_of_quot
import Theorems.hex_96.hex_66.Thm_Formalism_L2_Host_CharEx_aF_mem
import Theorems.hex_30.hex_85.Thm_Formalism_L2_Host_CharEx_aFi_mem
import Theorems.hex_13.hex_c9.Thm_Formalism_L2_Host_CharEx_exists_hchar_eq_on
import Theorems.hex_9e.hex_ee.Thm_Formalism_L2_Host_CharEx_infDiag_mem
import Theorems.hex_c4.hex_d9.Thm_Formalism_L2_Host_CharEx_isUnitary_of_unitIdeles
import Theorems.hex_d1.hex_c5.Thm_Formalism_L2_Host_CharEx_localIdele_mem
import Theorems.hex_ba.hex_2e.Thm_Formalism_L2_Host_CharEx_resFin_eq
import Theorems.hex_6a.hex_9d.Thm_Formalism_L2_Host_CharEx_resInf_eq
import Theorems.hex_d0.hex_b2.Thm_IdeleUnitsOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
open Formalism.L2.Col
variable {X : Fields} (σ₀ : X.K →+* ℂ)
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (hD : DivExtC) (hO : OpenUnits X.E) {Pr : Primes X} {m : ℕ} {Ch : Chars X Pr m} {e : X.Tau → ℚ}
    {j : Fin m} {Φ : Ideles X.E →* ℂˣ} (hq : MuZeroQuasiCharacterCondition σ₀ Ch e j Φ) : ∃ χ : HChar X.E, Col.IsMu0 Ch σ₀ e j χ := by
  obtain ⟨χ, hχ⟩ := exists_hchar_eq_on hD hO (unitF (L := X.E) X.F) le_sup_left Φ hq.cont hq.glob
  have hU : ∀ u ∈ unitIdeles X.E, χ.1 u = Φ u := fun u hu => hχ u (le_sup_left (b := idF (L := X.E) X.F) hu)
  have hloc : ∀ v x, IsUnitAt v x → χ.loc v x = Φ (localIdele X.E v x) := fun v x hx => hU _ (localIdele_mem hx)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isUnitary_of_unitIdeles χ fun u hu => by rw [hU u hu]; exact hq.unitU u hu
  · exact ⟨fun v k => by rw [resFin_eq, hχ _ (aF_mem _ v k)]; exact hq.trivFin v k,
      fun w k => by rw [resInf_eq, hχ _ (aFi_mem _ w k)]; exact hq.trivInf w k⟩
  · obtain ⟨n, hn, hi⟩ := hq.inf
    refine ⟨n, hn, fun k => ?_⟩
    show ((χ.1 (infDiag k) : ℂˣ) : ℂ) = _
    rw [hU _ (infDiag_mem k)]; exact hi k
  · intro v hv x hx
    rw [hloc v x hx]; exact hq.unr v hv x hx
  · intro v x hx h1
    rw [hloc v x hx]; exact hq.tame v x hx h1
  · intro w x y c hx hc
    show ((χ.loc w.1 (atFin w.1 x) : ℂˣ) : ℂ) = _
    rw [hloc w.1 _ (isUnitAt_of_quot hx hc)]; exact hq.atg w x y c hx hc
end Formalism.L2.Host.CharEx
