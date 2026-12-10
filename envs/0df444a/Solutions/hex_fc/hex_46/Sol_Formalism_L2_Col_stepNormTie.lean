-- Prove2me | solution 1 for Formalism.L2.Col.stepNormTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:35.017669+00:00
-- url     : https://prove2.me/submissions/a19d0da2-9ac7-454c-ba14-a06bd7b9b13d

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
import Definitions.hex_77.hex_a0.Def_Formalism_LocalToGlobal_Columns_TiedValBwP
import Definitions.hex_27.hex_30.Def_Formalism_LocalToGlobal_Columns_TiedValAll
import Theorems.hex_6d.hex_b2.Thm_Formalism_L2_Col_normTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m)
namespace Formalism.L2.Col
theorem _root_.solution : CF.NormTie (valuationAgreementConcrete a hS hH hP u i hi) :=
  normTie a hS hH hP u i hi _ (valuationAgreementConcrete a hS hH hP u i hi) rfl
end Formalism.L2.Col
