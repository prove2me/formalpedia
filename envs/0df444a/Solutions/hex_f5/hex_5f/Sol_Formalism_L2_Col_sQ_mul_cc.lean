-- Prove2me | solution 1 for Formalism.L2.Col.sQ_mul_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:42.915451+00:00
-- url     : https://prove2.me/submissions/0f72fc90-7ee9-4c88-bf35-6ec8c980f94b

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_6d.hex_b3.Thm_Formalism_L2_Col_j_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d8.hex_75.Thm_Formalism_L2_Host_Frame_carry_iso
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Host.Frame.iso_coe



set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Col
theorem _root_.solution (ι : Qb →+* ℂ) (g : R.GG) (y : H.EQ) :
    T.sQ (g * R.cc) y = T.sQ g (cLL ι H.EQ y) := by
  obtain ⟨x, rfl⟩ := T.iso.surjective y
  have h1 : cLL ι H.EQ (T.iso x) = T.iso (H.conj x) := by
    apply Subtype.ext
    rw [cLL_coe, T.iso_coe, T.iso_coe, j_conj T ι]
  have h2 : H.sigmaOf (g * R.cc) = H.sigmaOf g * H.conj := map_mul (H.gal).symm g (R.cc)
  rw [h1, Frame.sQ, Frame.sQ, T.carry_iso, T.carry_iso, h2]
  rfl
end Formalism.L2.Col
