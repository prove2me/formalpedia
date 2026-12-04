-- Prove2me | solution 1 for Formalism.L2.Col.rlt_isCompact_intAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:35.743959+00:00
-- url     : https://prove2.me/submissions/44d68ae3-560f-4854-a31d-a54b65c24c7e

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_b9.hex_0c.Thm_Formalism_L2_Col_rlt_isCompact_intAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] rlt_top
attribute [local instance] rlt_isModTop
variable {F E}
namespace Formalism.L2.Col
theorem _root_.solution : IsCompact (Formalism.L2.Herm.intAf F E : Set 𝒜) := by
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 E)
  rw [← rlt_image_comb b hb]
  have := IsModuleTopology.toContinuousAdd 𝔸 𝒜
  exact (isCompact_univ_pi fun _ => rlt_isCompact_intAd).image (IsModuleTopology.continuous_of_linearMap _)
end Formalism.L2.Col
