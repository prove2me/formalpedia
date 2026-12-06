-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TC.GLev0.exists_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:01.082387+00:00
-- url     : https://prove2.me/submissions/7b6c35c9-bf1d-46f7-845c-33344a07d4dc

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_53.hex_72.Thm_GlobalTheory_Mem_Col2_TC_GLev0_sig_eq
import Theorems.hex_30.hex_3d.Thm_GlobalTheory_Mem_Col2_TC_GLev0_phi_one_tmul
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_97.hex_5d.Thm_GlobalTheory_Mem_Col2_LevRead_exists_prime
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g) (hG : G.piG = X.piG) (i : Fin 2)
    (v : HeightOneSpectrum (𝓞 B.host.F)) (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) :
    ∃ w ∈ (B.primes X).vG i, ∃ ρ : 𝓞 B.host.E ⧸ w.asIdeal →+* Formalism.L2.Forms.kv B.host.F v, w.under (𝓞 B.host.F) = v ∧
      ∀ (z : AfE B.host.F B.host.E) (c : 𝓞 B.host.E ⧸ w.asIdeal), HasRes w (adAt B.host.F w z) c →
        ∃ hh : G.phi i v h (prV (E := B.host.E) v z) ∈ v.adicCompletionIntegers B.host.F,
          IsLocalRing.residue (v.adicCompletionIntegers B.host.F) ⟨_, hh⟩ = ρ c := by
  obtain ⟨w, ρ, hu, hw, hz⟩ := exists_prime (G.phi i v h) (phi_one_tmul G i v h)
  refine ⟨w, ?_, ρ, hu, hz⟩
  have hPr := (BasePrimes.primes_ok B X).1
  have h0 : B.fields.conjO ((B.primes X).piG i) ≠ 0 := fun h0 => by
    have := hPr.piG_norm i
    rw [h0, mul_zero] at this
    exact (hPr.g_prime i).ne_zero (Nat.cast_eq_zero.1 this.symm)
  refine (Formalism.L2.Col.mem_divs h0 w).2 ((hw _).2 ?_)
  have := G.sp_pi i v h
  rw [hG, sig_eq] at this
  exact this
end GlobalTheory.Mem.Col2.TC.GLev0
