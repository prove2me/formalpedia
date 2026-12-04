-- Prove2me | solution 1 for Formalism.L2.Col.host_emb_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:17.943531+00:00
-- url     : https://prove2.me/submissions/f341daf6-ddcc-4cb9-b447-a873d04b88c8

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_f5.hex_5f.Thm_Formalism_L2_Col_sQ_mul_cc
import Theorems.hex_83.hex_c1.Thm_Formalism_L2_Col_hemb_val
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_70.hex_d8.Thm_Formalism_L2_Host_Frame_label
import Theorems.hex_7b.hex_0c.Thm_Formalism_L2_Host_Frame_sQ_acts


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
variable (ι : Qb →+* ℂ) (LL : Fld) [Normal ℚ LL] (hE : H.EQ ≤ LL)
include T
namespace Formalism.L2.Col
theorem _root_.solution (φ : H.EQ →+* CoF ι LL) : ∃ g : R.Psi,
    (∀ x, φ x = tauCo ι hE (embQ H.toHostRaw g) x) ∨
      ∀ x, φ x = tauCo ι hE (embQ H.toHostRaw g) (cLL ι H.EQ x) := by
  let s : H.EQ →ₐ[ℚ] Qb := RingHom.toRatAlgHom ((CoF.val ι LL).comp φ)
  obtain ⟨g, hg, -⟩ := T.label s
  have hs : s = T.sQ g := hg.unique (T.sQ_acts g)
  have hs' : ∀ x, CoF.val ι LL (φ x) = T.sQ g x := fun x => DFunLike.congr_fun hs x
  by_cases hgP : g ∈ R.Psi
  · refine ⟨⟨g, hgP⟩, Or.inl fun x => ?_⟩
    apply CoF.val_injective ι LL
    rw [hemb_val T, hs']
  · refine ⟨⟨g * R.cc, mul_cc_mem_Psi hgP⟩, Or.inr fun x => ?_⟩
    apply CoF.val_injective ι LL
    rw [hemb_val T, hs', sQ_mul_cc T ι, cLL_cLL]
end Formalism.L2.Col
