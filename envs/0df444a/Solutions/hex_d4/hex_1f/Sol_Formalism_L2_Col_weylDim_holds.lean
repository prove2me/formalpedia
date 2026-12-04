-- Prove2me | solution 1 for Formalism.L2.Col.weylDim_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:05:14.66981+00:00
-- url     : https://prove2.me/submissions/526adc6f-38ac-4eb3-958b-23b7af5ebc28

import Mathlib
import Definitions.hex_a0.hex_80.Def_Formalism_PeriodIntegrals_WeylProd
import Definitions.hex_84.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylProd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_ac.hex_bd.Def_Formalism_LocalToGlobal_Columns_InputsWeyl
import Theorems.hex_e7.hex_eb.Thm_Formalism_L2_Col_weylDim_of_weylProd
import Theorems.hex_59.hex_00.Thm_weyl_product_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (lam : DomWeight n) : WeylDim lam := weylDim_of_weylProd weyl_product_formula lam
end Formalism.L2.Col
