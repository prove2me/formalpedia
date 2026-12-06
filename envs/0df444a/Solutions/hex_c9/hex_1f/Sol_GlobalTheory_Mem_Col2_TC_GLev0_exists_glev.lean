-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.exists_glev
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:04:34.88293+00:00
-- url     : https://prove2.me/submissions/a38accac-7d01-483c-a53d-17badbc1ff1a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_fa.hex_2f.Thm_GlobalTheory_Mem_Col2_TC_GLev0_chi_prod
import Theorems.hex_57.hex_72.Thm_GlobalTheory_Mem_Col2_TC_GLev0_exists_natCast
import Theorems.hex_f7.hex_55.Thm_GlobalTheory_Mem_Col2_TC_GLev0_exists_w
import Theorems.hex_02.hex_5d.Thm_GlobalTheory_Mem_Col2_TC_GLev0_frame_one
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_Mem_Col2_TC_GLev0_lamJ_zero
import Theorems.hex_c4.hex_29.Thm_GlobalTheory_Mem_Col2_TC_GLev0_latS_iff
import Theorems.hex_60.hex_fb.Thm_GlobalTheory_Mem_Col2_TC_GLev0_mem_Uloc
import Theorems.hex_68.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_GLev0_norm_additiveCharacter_typePrime_eq_one
import Theorems.hex_30.hex_3d.Thm_GlobalTheory_Mem_Col2_TC_GLev0_phi_one_tmul
import Theorems.hex_e0.hex_55.Thm_GlobalTheory_Mem_Col2_TC_GLev0_prod_places
import Theorems.hex_c4.hex_34.Thm_GlobalTheory_Mem_Col2_TC_GLev0_redM_mat
import Theorems.hex_b7.hex_6e.Thm_GlobalTheory_Mem_Col2_TC_GLev0_supSum_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
end GlobalTheory.Mem.Col2.TC.GLev0
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
variable {u : B.Word} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
  (S : StepLevel B.host.F B.host.E B.sp.cm.sig (1 : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E) T f bad)
  {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
  {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
  (hR : I.Reads u I.mu0 0 (fun _ => ()) (fun _ => S.Lb) (fun _ => S.U) (fun _ => S.chi) y st k)
  (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g)
set_option maxHeartbeats 800000
include hR
theorem solution (hI : I.Ok) (hG : G.piG = X.piG)
    (hψ : ∀ j v h (w : {w // w ∈ (B.primes X).vGs}), w.1.under (𝓞 B.host.F) = v → ∀ n : ℕ,
      G.psi0 j v h (n : kv B.host.F v) = B.embLL (I.Ch.psi0 w (n : 𝓞 B.fields.E ⧸ w.1.asIdeal))) :
    ∃ V : GLev S G B.R.k B.R.t 0 B.R.k (B.R.N 0) false, ∀ j v h, V.fr j v h = 1 := by
  refine ⟨⟨fun _ _ _ => 1, fun i v h x => ?_, fun i v h => mem_Uloc I S hR G hI hG i v h, fun x => ?_, fun x => ?_⟩,
    fun _ _ _ => rfl⟩
  · exact frame_one _ (phi_one_tmul G i v h) (latS_iff (hR.lb ()) h) x
  · obtain ⟨h, h1, h2, h3⟩ := chi_prod I S hR hI x
    rw [h3]
    refine prod_places _ _ fun i v hv => ?_
    obtain ⟨w, hw, ρ, hu, hres⟩ := exists_w G hG i v hv
    refine ⟨w, hw, hu, ?_⟩
    have hw' : w ∈ (B.primes X).vGs := mem_vGs.2 ⟨i, hw⟩
    rw [redM_mat G i hv ρ hres (h2 ⟨w, hw'⟩), lamJ_zero ρ _ _ B.R.k B.R.m B.R.t]
    obtain ⟨n, hn⟩ := exists_natCast hw' (supSum B.R.k (SX B.R.k B.R.m 0) ((h ⟨w, hw'⟩)⁻¹).1)
    rw [← hn, map_natCast ρ, hψ i v hv ⟨w, hw'⟩ hu n, hn, supSum_inv _ (h1 ⟨w, hw'⟩), AddChar.map_neg_eq_inv, map_inv₀, inv_inv]
  · obtain ⟨h, -, -, h3⟩ := chi_prod I S hR hI x
    rw [h3, norm_prod]
    exact Finset.prod_eq_one fun w _ => norm_additiveCharacter_typePrime_eq_one I w _
