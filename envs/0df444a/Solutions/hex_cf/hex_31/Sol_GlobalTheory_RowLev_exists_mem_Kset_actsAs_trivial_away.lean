-- Prove2me | solution 1 for GlobalTheory.RowLev.exists_mem_Kset_actsAs_trivial_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:59.603908+00:00
-- url     : https://prove2.me/submissions/31634eea-8253-45fc-8f57-c1976c0300a4

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_49.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdelesStatement
import Definitions.hex_4c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryStabilizerLiftOfSplitIdempotentStatement
import Definitions.hex_da.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemKsetActsAsGLModSplitPrime
import Theorems.hex_35.hex_71.Thm_GlobalTheory_RowLev_sigR_sigR_af
import Theorems.hex_c8.hex_24.Thm_GlobalTheory_RowLev_isHerm_af
import Theorems.hex_0d.hex_c9.Thm_GlobalTheory_RowLev_isUnit_det_af
import Theorems.hex_31.hex_1f.Thm_GlobalTheory_AdelicLattice_adelicLattice_selfDual
import Theorems.hex_53.hex_f1.Thm_GlobalTheory_AdelicLattice_adelicLattice_spec
import Theorems.hex_2b.hex_92.Thm_GlobalTheory_RowLev_PlFrame_ker_r
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_15.hex_8a.Thm_GlobalTheory_RowLev_extId_mul_sup_natCast_conj
import Theorems.hex_bc.hex_87.Thm_GlobalTheory_RowLev_intAf_approx_inter_unit_conj
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_T_exists_prime_idempotent_integralAdeles
import Theorems.hex_dd.hex_cf.Thm_GlobalTheory_T_exists_unitary_stabilizer_lift_of_split_idempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev
namespace GlobalTheory.RowLev
theorem _root_.solution : ∀ (I : AutInst) (N p : ℕ) (w : HeightOneSpectrum (𝓞 I.E)) (fr : PlFrame I N p w), I.n = N → p.Prime → Ideal.absNorm w.asIdeal = p → ¬ IsConj I w w → ∀ M : GL (Fin N) (ZMod p), ∃ x ∈ I.Kset, (∀ (y : I.Lf) (h : I.fmat x *ᵥ (y : Fin I.n → _) ∈ I.Lf), fr.c ⟨_, h⟩ = (M : Matrix (Fin N) (Fin N) (ZMod p)) *ᵥ fr.c y) ∧ ∀ u : HeightOneSpectrum (𝓞 I.E), u ≠ w → ¬ IsConj I w u → ∀ y ∈ I.Lf, (I.fmat x - 1) *ᵥ y ∈ extId I u.asIdeal • I.Lf := by
  intro I N p w fr hN hp hw hw' M
  subst hN
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ε, hεε, h1ε, hεu, hεt, hεσ⟩ := GlobalTheory.T.exists_prime_idempotent_integralAdeles I w
  have hA := GlobalTheory.RowLev.intAf_approx_inter_unit_conj I 1 le_rfl
  have hL := GlobalTheory.AdelicLattice.adelicLattice_spec I 1 le_rfl
  have hX := GlobalTheory.RowLev.extId_mul_sup_natCast_conj I
  have hker : ∀ z, fr.r z = 0 ↔ z ∈ extId I w.asIdeal := fun z => by
    rw [← RingHom.mem_ker, fr.ker_r]
  have hrε : fr.r ε = 1 := by
    have h0 : fr.r (1 - ε) = 0 := (hker _).2 h1ε
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨x, hxU, hxS, hact, htriv⟩ := GlobalTheory.T.exists_unitary_stabilizer_lift_of_split_idempotent (I.E ⊗[I.F] Af I.F) (Formalism.UG.sigR I.cm.sig (Af I.F))
    (IntAf I.F I.E) I.n (I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))) I.Lf (ZMod p) fr.r fr.c ε
    (fun a => sigR_sigR_af I a) (fun a ha => hA.2.2.2 a ha) (isHerm_af I) (isUnit_det_af I)
    hL.2.2.2.1 hL.2.2.1 (fun y => GlobalTheory.AdelicLattice.adelicLattice_selfDual I y) hεε (hεσ hw') hrε
    (ZMod.ringHom_surjective fr.r) (fun z hz => hεt z fun h => hz ((hker z).2 h)) fr.c_surj
    (fun y hy => by rw [fr.ker_r]; exact (fr.c_ker y).1 hy) M
  refine ⟨⟨x, hxU⟩, hxS, fun y h => hact y h, ?_⟩
  intro u hu hcu y hy
  obtain ⟨z, hz, e⟩ := htriv y hy
  obtain ⟨u', hu'⟩ := hX.2.2.2.1 u
  have hu'w : u' ≠ w := by
    rintro rfl
    exact hcu (hX.2.2.2.2.1 u u' hu')
  obtain ⟨z', hz', hz'e⟩ := hX.2.2.2.2.2.2 u' u (hX.2.2.2.2.1 u u' hu') ε (hεu u' hu'w)
  have hmem : ε + z' ∈ extId I u.asIdeal := add_mem (hεu u hu) hz'
  have hfin : (I.fmat ⟨x, hxU⟩ - 1) *ᵥ y = (ε + z') • z := by
    change ((x : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) - 1) *ᵥ y = _
    rw [e, ← hz'e]
    rfl
  rw [hfin]
  exact Submodule.smul_mem_smul hmem hz
end GlobalTheory.RowLev
