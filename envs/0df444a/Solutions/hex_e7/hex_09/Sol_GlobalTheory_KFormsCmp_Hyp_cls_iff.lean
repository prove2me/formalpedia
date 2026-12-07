-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.cls_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:57.775063+00:00
-- url     : https://prove2.me/submissions/d38f3473-5315-42bb-a612-5adf6163ca84

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_90.hex_56.Thm_GlobalTheory_KFormsCmp_Hyp_over_up
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_KFormsCmp_exists_down
import Theorems.hex_85.hex_a1.Thm_GlobalTheory_KFormsCmp_Hyp_moves_iff
import Theorems.hex_c2.hex_00.Thm_GlobalTheory_KFormsCmp_moves_refl
import Theorems.hex_93.hex_30.Thm_GlobalTheory_KFormsCmp_Hyp_moves_eucl
import Theorems.hex_1a.hex_70.Thm_GlobalTheory_KFormsCmp_Hyp_valid_iff
import Theorems.hex_e9.hex_27.Thm_GlobalTheory_KFormsCmp_none_top
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {T : ChainData D u μ}
  {abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R))}
  {dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ}
variable {rep : ∀ i, (D.chTw u μ).cls i → APt T i}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) (hS : TopSame T abelian₂ dep) (hr : RepOver T rep) :
    AmbientLatticeAvoidance.ClsTie T.Ch T.sel T.xi T.cst T.L abelian₂ dep (D.chTw u μ) T.w rep ↔
      ∀ i ≤ D.R.m, (∀ c, T.Admissible i (T.rep i c)) ∧
        ∀ x, T.Admissible i x → ∃! c, ∃ γ a, T.Moves i (T.rep i c) x γ a := by
  refine forall₂_congr fun i hi => ?_
  have hv : (∀ c, AmbientLatticeAvoidance.Pt.Valid T.Ch T.sel T.xi T.cst T.L (rep i c)) ↔ ∀ c, T.Admissible i (T.rep i c) :=
    forall_congr' fun c => H.valid_iff hi (hr i hi c)
  rw [hv]
  refine and_congr_right fun hA => ?_
  have hb : ∀ c, (rep i c).2.1 = none → i = D.R.m := fun c e => none_top hi (hA c) ((hr i hi c).idx.trans e)
  constructor
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨a, ha⟩ := exists_down x hx.2.2.1
    obtain ⟨c, γ, z, hc⟩ := h2 a ((H.valid_iff hi ha).2 hx)
    have hc' := (H.moves_iff hS (hr i hi c) ha (hb c) γ _).2 ⟨z, hc, rfl⟩
    refine ⟨c, ⟨γ, _, hc'⟩, ?_⟩
    rintro c' ⟨γ', a', h'⟩
    obtain ⟨a'', h''⟩ := H.moves_eucl (none_top hi (hA c')) h' hc'
    obtain ⟨z', hz, -⟩ := (H.moves_iff hS (hr i hi c') (hr i hi c) (hb c') _ _).1 h''
    exact h1 _ _ _ _ hz
  · intro h
    refine ⟨fun c c' γ z hz => ?_, fun a ha => ?_⟩
    · exact (h _ (hA c')).unique ⟨γ, _, (H.moves_iff hS (hr i hi c) (hr i hi c') (hb c) γ _).2 ⟨z, hz, rfl⟩⟩
        ⟨1, moves_refl _⟩
    · have ho := H.over_up a ha.2.2.2
      obtain ⟨c, ⟨γ, α, hc⟩, -⟩ := h _ ((H.valid_iff hi ho).1 ha)
      obtain ⟨z, hz, -⟩ := (H.moves_iff hS (hr i hi c) ho (hb c) γ α).1 hc
      exact ⟨c, γ, z, hz⟩
end Hyp
end GlobalTheory.KFormsCmp
