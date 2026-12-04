-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.conjP_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:17:44.572569+00:00
-- url     : https://prove2.me/submissions/38371573-d8ce-4898-b273-f2d3f4bc396a

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_60.hex_4f.Thm_Formalism_L2_Col_HeckeExHost_conjO_alg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {X : Fields}
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hX : X.Ok) (P : HeightOneSpectrum (𝓞 X.E)) : (conjPrime₂ P).under (𝓞 X.F) = P.under (𝓞 X.F) := by
  have key : (P.asIdeal.comap X.conjO).comap (algebraMap (𝓞 X.F) (𝓞 X.E)) =
      P.asIdeal.comap (algebraMap (𝓞 X.F) (𝓞 X.E)) := by
    rw [Ideal.comap_comap, show X.conjO.comp (algebraMap (𝓞 X.F) (𝓞 X.E)) = algebraMap (𝓞 X.F) (𝓞 X.E) from
      RingHom.ext fun a => conjO_alg hX a]
  ext1
  exact key
end Formalism.L2.Col.HeckeExHost
