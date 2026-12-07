-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.locQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:35:11.139665+00:00
-- url     : https://prove2.me/submissions/54df0bb8-4bb6-4ecd-969f-ee195eb8897d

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
import Theorems.hex_0b.hex_55.Thm_GlobalTheory_KFormsCmp_Hyp_topLev
import Theorems.hex_00.hex_4b.Thm_GlobalTheory_KFormsCmp_Hyp_top_inv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
  (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
  (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ)
variable {T abelian₂ dep}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) (hS : TopSame T abelian₂ dep) {i : ℕ} {b : Option (T.L.β i)} (hb : b = none → i = D.R.m)
    (P : QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K)) (c : GLint T.X.E (D.R.N i) P.1) :
    (∀ z, LocQ T abelian₂ dep i b P c z → ∃ v, LocB T i b (inQ T P) (c⁻¹).1 v ∧ v * z = 1) ∧
      ∀ v, LocB T i b (inQ T P) (c⁻¹).1 v → ∃ z, LocQ T abelian₂ dep i b P c z ∧ v * z = 1 := by
  cases b with
  | some al =>
    have key : ∀ (hc : c ∈ (T.L.levQ i al P).H) (r : AutY T.X D.R i),
        r ∈ Loc.Cbe (Jat (Pr := T.Pr) T.cst.sharp i P.1) (T.L.h i al (inQ T P)) →
        (∀ x, r (Loc.inX T.X.E (D.R.N i) (cOf D.R i) x) = Loc.inX T.X.E (D.R.N i) (cOf D.R i) ((c⁻¹).1 x)) →
        chiInv T.Ch T.sel T.xi T.cst i (inQ T P) (T.L.h i al (inQ T P)) r *
          (((T.L.levQ i al P).lam ⟨c, hc⟩ : T.X.Kˣ) : T.X.K) = 1 := fun hc r h1 h2 => by
      rw [← H.hL.chrQ i al P (⟨c, hc⟩ : (T.L.levQ i al P).H)⁻¹ r h1 h2, ← Units.val_mul, ← map_mul,
        inv_mul_cancel, map_one, Units.val_one]
    constructor
    · rintro z ⟨hc, rfl⟩
      have h0 := inv_mem hc
      rw [H.hL.grpQ i al P, Subgroup.mem_subgroupOf] at h0
      obtain ⟨r, h1, h2⟩ := h0
      exact ⟨_, ⟨r, ⟨h1, h2⟩, rfl⟩, key hc r h1 h2⟩
    · rintro v ⟨r, ⟨h1, h2⟩, rfl⟩
      have hc : c ∈ (T.L.levQ i al P).H := by
        rw [← inv_mem_iff, H.hL.grpQ i al P, Subgroup.mem_subgroupOf]
        exact ⟨r, h1, h2⟩
      exact ⟨_, ⟨hc, rfl⟩, key hc r h1 h2⟩
  | none =>
    obtain rfl := hb rfl
    constructor
    · intro z h1
      replace h1 := (H.topLev hS (inQ T P) c.1 z).1 h1
      obtain ⟨v, h3, h4⟩ := H.top_inv h1 (one_mem _)
      rw [mul_one] at h3
      exact ⟨v, h3, by rw [mul_comm, h4]⟩
    · intro v h1
      obtain ⟨z, h3, h4⟩ := H.top_inv h1 (one_mem _)
      rw [mul_one, Subgroup.coe_inv, inv_inv] at h3
      exact ⟨z, (H.topLev hS (inQ T P) _ z).2 h3, h4⟩
end Hyp
end GlobalTheory.KFormsCmp
