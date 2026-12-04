-- Prove2me | solution 1 for Formalism.L2.Col.hostFields_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:15.769648+00:00
-- url     : https://prove2.me/submissions/8c644253-257c-424c-a830-feea9cbda8bb

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_ba.hex_dc.Thm_Formalism_L2_Col_hostLeCmH
import Theorems.hex_67.hex_6c.Thm_Formalism_L2_Col_totReal_FQ
import Theorems.hex_03.hex_5c.Thm_Formalism_L2_Col_finrank_FQ
import Theorems.hex_ab.hex_80.Thm_Formalism_L2_Col_host_rankE
import Theorems.hex_c4.hex_d6.Thm_Formalism_L2_Col_host_conjE
import Theorems.hex_9f.hex_fa.Thm_Formalism_L2_Col_host_emb_inj
import Theorems.hex_99.hex_21.Thm_Formalism_L2_Col_host_emb_ne
import Theorems.hex_e5.hex_74.Thm_Formalism_L2_Col_host_emb_all
import Theorems.hex_a7.hex_64.Thm_Formalism_L2_Col_host_quad
import Theorems.hex_53.hex_70.Thm_Formalism_L2_Col_host_star_F
import Theorems.hex_de.hex_ab.Thm_Formalism_BasicNotions_factCardPsi
import Theorems.hex_e0.hex_88.Thm_Formalism_HC_HostRaw_KQ_le_EQ
import Theorems.hex_f6.hex_9f.Thm_Formalism_L2_DIV_sig0Conj
import Theorems.hex_a5.hex_87.Thm_Formalism_L2_DIV_tauStar
import Theorems.hex_90.hex_9f.Thm_Formalism_L2_DIV_totComplex
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists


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
namespace Formalism.L2.Col
theorem _root_.solution {R : Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
    (hE : H.EQ ≤ LL) : (hostFields H.toHostRaw ι LL hE).Ok := by
  obtain ⟨T⟩ := Frame.exists H
  have hd : 0 < H.d := H.hyp.2.1.pos
  have hK : KQ H.d ≤ H.EQ := H.KQ_le_EQ
  exact
    { realF := totReal_FQ _
      rankE := host_rankE T
      star_F := fun x => host_star_F _ ι x
      conjE := host_conjE _ ι
      cplxE := totComplex ι H.EQ H.d hd hK
      emb_star := fun τ x =>
        (tauStar ι _ LL hE (hostLeCmH ι _) (embQ H.toHostRaw _) x (cLL ι H.EQ x) (cLL_coe ι _ x)).symm
      card_Tau := by
        show Fintype.card (R.Psi) = Module.finrank ℚ H.FQ
        rw [finrank_FQ T, ← Nat.card_eq_fintype_card, (factCardPsi R H).1]
        rfl
      emb_inj := fun g g' h => host_emb_inj T ι LL hE g g' (fun x => DFunLike.congr_fun h x)
      emb_ne := fun g g' h => host_emb_ne T ι LL hE g g' (fun x => DFunLike.congr_fun h x)
      emb_all := fun φ => by
        obtain ⟨g, h⟩ := host_emb_all T ι LL hE φ
        exact ⟨g, h.imp (fun h => RingHom.ext h) (fun h => RingHom.ext h)⟩
      cplxK := totComplex ι LL H.d hd (hK.trans hE)
      normalK := (inferInstance : Normal ℚ LL)
      conjK := ⟨sig0 ι LL, sig0Conj ι LL⟩
      quad := host_quad T ι LL hE }
end Formalism.L2.Col
