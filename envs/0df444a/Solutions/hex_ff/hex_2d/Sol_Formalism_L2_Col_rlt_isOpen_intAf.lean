-- Prove2me | solution 1 for Formalism.L2.Col.rlt_isOpen_intAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:46:43.123547+00:00
-- url     : https://prove2.me/submissions/13cae7e5-678b-44a7-8eb3-f68079b65e43

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_1d.hex_24.Thm_Formalism_L2_Col_rlt_isOpen_intAd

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
theorem _root_.solution : IsOpen (Formalism.L2.Herm.intAf F E : Set 𝒜) := by
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 E)
  rw [← rlt_image_comb b hb]
  exact IsModuleTopology.isOpenMap_of_surjective (rlt_comb_surj b hb) _ (isOpen_set_pi Set.finite_univ fun _ _ => rlt_isOpen_intAd)
end Formalism.L2.Col
