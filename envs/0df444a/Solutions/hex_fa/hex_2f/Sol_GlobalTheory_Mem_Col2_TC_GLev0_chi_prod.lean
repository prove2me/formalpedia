-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.chi_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:48.923984+00:00
-- url     : https://prove2.me/submissions/428e150f-003a-488c-b6b3-caa6dbbd4847

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_5c.hex_d2.Thm_GlobalTheory_Mem_Col2_TC_GLev0_exists_red_conj
import Theorems.hex_26.hex_61.Thm_GlobalTheory_Mem_Col2_TC_GLev0_conj_eq
import Theorems.hex_4b.hex_a6.Thm_GlobalTheory_Mem_Col2_TC_GLev0_mem_colLev_zero
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_Mem_Col2_TC_GLev0_chi_eq
import Theorems.hex_c4.hex_29.Thm_GlobalTheory_Mem_Col2_TC_GLev0_latS_iff
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_g_mem_under
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_Mem_Col2_TC_GLev0_k_triv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (hI : I.Ok) (x : S.U) : ∃ h : GLG B.host.E (B.R.N 0) (B.primes X).vGs,
    (∀ w, h w ∈ uniUT (B.R.N 0) (𝓞 B.host.E ⧸ w.1.asIdeal) B.R.k []) ∧ (∀ w : (B.primes X).vGs, IsRed w.1 x.1 ((h w)⁻¹).1) ∧
      ((S.chi x : ℂˣ) : ℂ) = ∏ w : (B.primes X).vGs, B.embLL (I.Ch.psi0 w (supSum B.R.k (SX B.R.k B.R.m 0) (h w).1)) := by
  obtain ⟨c, -⟩ := hR.onto ()
  obtain ⟨p, hp, -⟩ := hR.k_std ()
  have hex : ∀ w : (B.primes X).vGs, ∃ A : GL (Fin (B.R.N 0)) (𝓞 B.host.E ⧸ w.1.asIdeal),
      IsRed w.1 ((k ())⁻¹ * x.1⁻¹ * k ()) A.1 ∧ IsRed w.1 x.1 (A⁻¹).1 := fun w => by
    obtain ⟨i, hi⟩ := mem_vGs.1 w.2
    exact exists_red_conj S rfl (latS_iff (hR.lb ()) (g_mem_under hi)) (k_triv I S hR (g_mem_under hi)) x.2
  choose A hA hA' using hex
  have hy : y c ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0) :=
    (mul_inv_cancel_right (y c) (k ())) ▸ mul_mem (hR.pt c).uni (inv_mem hp.uni)
  obtain ⟨h, h1, h2, h3⟩ := chi_eq I hI hR c x.2 (conj_eq (y c) x.1 (k ()))
    (mul_mem (mul_mem hy ((S.U_eq _).1 x.2).1) hp.uni) hA
  refine ⟨h, fun w => (mem_colLev_zero I).1 (h1 w), fun w => ?_, h3.trans (map_prod _ _ _)⟩
  have e : h w = A w := Units.ext (h2 w)
  exact e ▸ hA' w
end GlobalTheory.Mem.Col2.TC.GLev0
