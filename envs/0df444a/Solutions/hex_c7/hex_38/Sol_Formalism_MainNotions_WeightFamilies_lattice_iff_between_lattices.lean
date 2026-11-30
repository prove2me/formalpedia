-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.lattice_iff_between_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:44:30.373016+00:00
-- url     : https://prove2.me/submissions/f3cee90d-6075-482b-b263-2798cbfff595

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Theorems.hex_64.hex_ca.Thm_Formalism_MainNotions_WeightFamilies_isLattice_of_le_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution {D : D7} (X : Prov D) : adm1 X ↔ Between X := by
  constructor
  · intro h j hj hjm ka
    exact ⟨X.Mlat j ka, X.Mlat j ka, h j hj hjm ka, h j hj hjm ka, le_rfl, le_rfl⟩
  · intro h j hj hjm ka
    obtain ⟨N₁, N₂, h₁, h₂, ha, hb⟩ := h j hj hjm ka
    exact isLattice_of_le_of_le h₁ h₂ ha hb
end Formalism.MainNotions.WeightFamilies
