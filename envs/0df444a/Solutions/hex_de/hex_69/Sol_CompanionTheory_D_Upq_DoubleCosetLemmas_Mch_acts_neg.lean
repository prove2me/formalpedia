-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.acts_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:05.673548+00:00
-- url     : https://prove2.me/submissions/4ba90290-6db1-497a-baff-4f86bd97321e

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_dc.hex_f5.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_heckeVec_central
import Theorems.hex_ec.hex_3b.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_satEig_top
import Theorems.hex_29.hex_9d.Thm_GlobalTheory_WeylGL_Tj_eq
import Theorems.hex_e5.hex_7d.Thm_GlobalTheory_WeylGL_tor_add
import Theorems.hex_e7.hex_be.Thm_GlobalTheory_WeylGL_tor_const_comm
import Theorems.hex_2d.hex_8e.Thm_GlobalTheory_WeylGL_tor_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution {m : ℕ} {ϖ : Cv v} (hu : IsUnifV K v ϖ) (h0 : ϖ ≠ 0) (B : Multiset ℂˣ) :
    Acts (dosetInd ℂ (KGL v m) (tor h0 fun _ => -1)) B ((B.prod⁻¹ : ℂˣ) : ℂ) := by
  intro V _ _ ρ x hx
  have h1 := hx.2.2.2 ϖ hu m le_rfl
  rw [Tj_eq h0, satEig_top _ _ hx.2.2.1] at h1
  simp only [Fin.is_lt, if_true] at h1
  rw [heckeVec_central hx.2.1 (tor_const_comm h0 1)] at h1
  rw [heckeVec_central hx.2.1 (tor_const_comm h0 (-1))]
  have h2 : tor h0 (fun _ : Fin m => -1) * tor h0 (fun _ => 1) = 1 := by
    rw [← tor_add]; ext1; simp [tor_val]
  have h3 := congrArg (ρ (tor h0 fun _ : Fin m => -1)) h1
  rw [← Module.End.mul_apply, ← map_mul, h2, map_one, Module.End.one_apply, map_smul] at h3
  conv_rhs => rw [h3, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
