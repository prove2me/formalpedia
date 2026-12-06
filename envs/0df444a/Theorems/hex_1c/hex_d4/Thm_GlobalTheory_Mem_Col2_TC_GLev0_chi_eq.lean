-- Prove2me | Theorems.hex_1c.hex_d4.Thm_GlobalTheory_Mem_Col2_TC_GLev0_chi_eq
-- name    : GlobalTheory.Mem.Col2.TC.GLev0.chi_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:04.691165+00:00
-- url     : https://prove2.me/theorems/1cd4d353-1280-5ff3-bc1c-8e15d16a7436
-- title:
--   GLev0: chi eq
-- statement:
--   The GLev0 construction uses the chi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L314-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L314-L350

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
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

theorem GlobalTheory.Mem.Col2.TC.GLev0.chi_eq (hI : I.Ok) {u : B.Word} {Lb : Unit → Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    {U : Unit → Subgroup (GA B (B.R.N 0))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
    {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
    (hR : I.Reads u I.mu0 0 (fun _ => ()) Lb U chi y st k) (c : (I.stp u I.mu0 0).Cl) {x m : GA B (B.R.N 0)}
    (hx : x ∈ U ()) (hxm : y c * x * k () = y c * k () * m⁻¹) (hu : y c * x * k () ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0))
    {A : ∀ w : (B.primes X).vGs, Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (𝓞 B.host.E ⧸ w.1.asIdeal)}
    (hA : ∀ w : (B.primes X).vGs, IsRed w.1 m (A w)) :
    ∃ h : GLG B.host.E (B.R.N 0) (B.primes X).vGs, (∀ w, h w ∈ (colLev I.Ch 0 w).H) ∧ (∀ w, (h w : Matrix _ _ _) = A w) ∧
      ((chi () ⟨x, hx⟩ : ℂˣ) : ℂ) = B.embLL (∏ w : (B.primes X).vGs,
        I.Ch.psi0 w (supSum B.R.k (SX B.R.k B.R.m 0) ((h w : GL _ _) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) _))) := by sorry
