-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.lev_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:47.620477+00:00
-- url     : https://prove2.me/submissions/6caa430b-4344-429b-a8e1-9fb8b3b7824a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_d4.hex_16.Thm_GlobalTheory_Mem_Col2_TC_GLev0_notMem_twistPrimes_initialTuple
import Theorems.hex_31.hex_e2.Thm_GlobalTheory_Mem_Col2_TC_GLev0_levelTypePrimes_stepZero_eq_colLev
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_Mem_Col2_TC_GLev0_coset0
import Theorems.hex_90.hex_f9.Thm_GlobalTheory_Mem_Col2_TC_GLev0_ufGL_eq_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_2f.hex_ca.Thm_GlobalTheory_Mem_Col2_IsPtOf_of_extTo
import Theorems.hex_10.hex_06.Thm_GlobalTheory_Mem_Col2_LevRead_eq_of_smul_eq
import Theorems.hex_86.hex_04.Thm_GlobalTheory_Mem_Col2_LevRead_isPtOf_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (hI : I.Ok) {u : B.Word} {Lb : Unit → Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    {U : Unit → Subgroup (GA B (B.R.N 0))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
    {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
    (hR : I.Reads u I.mu0 0 (fun _ => ()) Lb U chi y st k) (c : (I.stp u I.mu0 0).Cl) {x m : GA B (B.R.N 0)}
    (hxm : y c * x * k () = y c * k () * m⁻¹) (hm : m ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0))
    (h1 : ∀ i j, (m : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j ∈ RInt B.host.F B.host.E)
    (h2 : ∀ i j, ((m⁻¹ : GA B (B.R.N 0)) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j ∈
      RInt B.host.F B.host.E)
    (hT : ∀ P ∈ (B.primes X).vT u, ∀ i j, adAt B.host.F P ((m : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j) =
      adAt B.host.F P (((1 : GA B (B.R.N 0)) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j))
    {h : GLG B.host.E (B.R.N 0) (B.primes X).vGs} (hh : ∀ w : (B.primes X).vGs, IsRed w.1 m (h w : Matrix _ _ _)) :
    x ∈ U () ↔ ∀ w, h w ∈ (colLev I.Ch 0 w).H := by
  have hQ := notMem_twistPrimes_initialTuple I
  set p0 := ((I.stp u I.mu0 0).rep c).1.1 with hp0def
  have hp0 : IsPtOf B.sp.cm (y c * k ()) p0 :=
    (hR.pt c).of_extTo (fun P hP => absurd hP (hQ P)) (Finset.disjoint_right.2 fun {P} hP => absurd hP (hQ P))
  have hq := isPtOf_mul hQ hp0 hm h1 h2 (fun P hP => hT P hP) hh 1
  rw [← hxm] at hq
  rw [hR.lev c x _ hq]
  constructor
  · rintro ⟨κ, hg, he, -⟩
    have hγ : κ.1 = 1 := ufGL_eq_one hg
    have e : ((1, κ.2.1.1, κ.2.2.1) : UF B.host.E (B.R.N 0) × GLG B.host.E (B.R.N 0) (B.primes X).vGs ×
        GLQ B.host.E (B.R.N 0) (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))) • p0 =
        ((1, h, 1) : UF B.host.E (B.R.N 0) × GLG B.host.E (B.R.N 0) (B.primes X).vGs ×
        GLQ B.host.E (B.R.N 0) (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))) • p0 := by
      rw [← he, ← hγ]
      rfl
    have e2 := eq_of_smul_eq p0 e
    have hmem : (κ.2.1 : GLG B.host.E (B.R.N 0) (B.primes X).vGs) ∈ (colLev I.Ch 0).grp := by
      have h3 := κ.2.1.2
      generalize (κ.2.1 : GLG B.host.E (B.R.N 0) (B.primes X).vGs) = g at h3
      rwa [levelTypePrimes_stepZero_eq_colLev I hI u c.1] at h3
    intro w
    rw [← e2]
    exact hmem w (Set.mem_univ _)
  · intro hmem
    have hmem' : h ∈ (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) 0 c.1).grp := by
      rw [levelTypePrimes_stepZero_eq_colLev I hI u c.1]
      exact fun w _ => hmem w
    refine ⟨(1, ⟨h, hmem'⟩, 1), map_one (ufGL B.host.E (B.R.N 0)), rfl, ?_⟩
    rw [coset0, coset0]
end GlobalTheory.Mem.Col2.TC.GLev0
