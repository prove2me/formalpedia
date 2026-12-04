-- Prove2me | solution 1 for Formalism.L2.Col.host_conjE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:06.741235+00:00
-- url     : https://prove2.me/submissions/7932caa3-c10d-43ba-ac3b-9d3978e9d033

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_ba.hex_dc.Thm_Formalism_L2_Col_hostLeCmH
import Theorems.hex_d8.hex_be.Thm_Formalism_L2_DIV_exists_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Col
theorem _root_.solution {φ₁ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ₁) (ι : Qb →+* ℂ) (φ : H.EQ →+* ℂ) (x : H.EQ) :
    φ (cLL ι H.EQ x) = starRingEnd ℂ (φ x) := by
  obtain ⟨τ, hτ⟩ := exists_ext ι H.EQ φ
  have h1 : τ ((cLL ι H.EQ x : H.EQ) : Qb) = φ (cLL ι H.EQ x) := hτ _
  have h2 : τ (x : Qb) = φ x := hτ x
  rw [← h1, ← h2, cLL_coe]
  exact hostLeCmH ι _ x.2 τ
end Formalism.L2.Col
