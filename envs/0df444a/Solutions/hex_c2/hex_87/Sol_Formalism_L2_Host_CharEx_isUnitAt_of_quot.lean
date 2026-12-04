-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.isUnitAt_of_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:43.776908+00:00
-- url     : https://prove2.me/submissions/7dbbc0d5-25c1-44cb-a15b-82c3068bbfc3

import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_db.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdeleUnitsOpen
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_b2.Thm_IdeleUnitsOpen
import Theorems.hex_6c.hex_07.Thm_Neutral_B1_valued_algebraMap_eq_one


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
theorem _root_.solution {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x : Lˣ} {y : 𝓞 L}
    {c : (𝓞 L ⧸ w.asIdeal)ˣ} (hx : (x : L) = (y : L)) (hc : (c : 𝓞 L ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal y) :
    IsUnitAt w (atFin w x) := by
  have hy : y ∉ w.asIdeal := by
    intro hm
    have h0 : (c : 𝓞 L ⧸ w.asIdeal) = 0 := by rw [hc]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    have : Nontrivial (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr w.isPrime.ne_top
    exact c.ne_zero h0
  show Valued.v (algebraMap L (w.adicCompletion L) (x : L)) = 1
  rw [hx]
  exact valued_algebraMap_eq_one L w y hy
end Formalism.L2.Host.CharEx
