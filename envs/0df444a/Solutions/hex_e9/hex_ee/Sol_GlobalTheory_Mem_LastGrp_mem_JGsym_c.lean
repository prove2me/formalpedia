-- Prove2me | solution 1 for GlobalTheory.Mem.LastGrp.mem_JGsym_c
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:16:18.480575+00:00
-- url     : https://prove2.me/submissions/e5617fa1-9305-4ed3-b311-e4eb502b1b27

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_CongLevel_extE_stab
import Theorems.hex_c4.hex_e5.Thm_GlobalTheory_Mem_LastGrp_extE_zero
import Theorems.hex_31.hex_5f.Thm_GlobalTheory_Mem_LastGrp_lv_flag
import Theorems.hex_7d.hex_1c.Thm_GlobalTheory_Mem_LastGrp_lv_lt
import Theorems.hex_d0.hex_b1.Thm_GlobalTheory_Mem_LastGrp_mem_symmetricFlagLattice_iff_of_no_extra
import Theorems.hex_77.hex_4e.Thm_GlobalTheory_Mem_LastGrp_stab_D
import Theorems.hex_53.hex_59.Thm_GlobalTheory_Mem_LastGrp_symmetricFlagBasisVector_eq_single_of_no_extra
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix
namespace Formalism.L2.Col
section SymFrame
end SymFrame
end Formalism.L2.Col
end
end
section
noncomputable section
open Matrix
namespace Formalism.L2.Col
section SymFrame
end SymFrame
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}
end Local
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}
end Local
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}
end Local
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}
end Local
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.LastGrp
open GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ}
theorem mem_JGsym0 (hd : ∀ a : E, IntAt P a → redP P a = 0 → IntAt P (a / (qOf P : E))) {k rS t : ℕ}
    (hn : rSym k rS ≤ n) (κ : GLint E n P)
    (h1 : ∀ x y : Fin n, lvSym k rS t y.1 < lvSym k rS t x.1 → redMat κ x y = 0)
    (h1' : ∀ x y : Fin n, lvSym k rS t y.1 < lvSym k rS t x.1 → redMat κ⁻¹ x y = 0)
    (h2 : ∀ x : Fin n, x.1 < rSym k rS → redMat κ x x = 1)
    (h3 : ∀ x y : Fin n, x.1 < k → y.1 = k + rS → redMat κ x y = 0) :
    GlobalTheory.CongLevel.extE 0 κ.1 ∈ LocE.JGsym P (qOf P) k rS (rSym k rS) t n 0 := by
  have hst : ∀ s, (s < rSym k rS ∨ ∃ i, s = rSym k rS + i * t) →
      GlobalTheory.CongLevel.extE 0 κ.1 ∈ stabL E (n + 0) (LocE.flagS P (qOf P) k rS n 0 s) := by
    intro s hs v
    rw [extE_zero, mem_symmetricFlagLattice_iff_of_no_extra, mem_symmetricFlagLattice_iff_of_no_extra]
    exact stab_D hd κ (fun y => LocE.bd5 k rS s ≤ symIdx k rS y) (fun l b hl hb => h1 l b (lv_flag hs hl hb))
      (fun l b hl hb => h1' l b (lv_flag hs hl hb)) v
  refine ⟨GlobalTheory.CongLevel.extE_stab P (qOf P) 0 _ κ.1 κ.2, fun s hs => hst s (Or.inr hs),
    fun s hs => ⟨hst s (Or.inl hs), ?_⟩⟩
  have hb : symIdxInv k rS s < n := by unfold symIdxInv rSym at *; split_ifs <;> omega
  rw [extE_zero, symmetricFlagBasisVector_eq_single_of_no_extra k rS s hb, mem_symmetricFlagLattice_iff_of_no_extra]
  intro l
  set b : Fin n := ⟨symIdxInv k rS s, hb⟩ with hbdef
  have ha := glint_entry κ l b
  have hbr : b.1 < rSym k rS := by
    show symIdxInv k rS s < rSym k rS
    unfold symIdxInv rSym at *; split_ifs <;> omega
  have hsg : IntAt P ((Pi.single b 1 : Sp E n) l) := by
    by_cases h : l = b
    · subst h; simpa using intAt_one
    · simpa [h] using intAt_zero
  rw [Pi.sub_apply]
  split_ifs with hl
  · rw [zpow_one]
    have key : redMat κ l b = (Pi.single b 1 : Fin n → 𝓞 E ⧸ P.asIdeal) l := by
      by_cases hlb : l = b
      · subst hlb
        rw [Pi.single_eq_same]
        exact h2 _ hbr
      · rw [Pi.single_eq_of_ne hlb]
        have hsb : symIdx k rS b.1 = s := symIdx_symIdxInv k rS s
        by_cases hsk : s = rS + k
        · have hb1 : b.1 = k + rS := by
            show symIdxInv k rS s = k + rS
            unfold symIdxInv; split_ifs <;> omega
          by_cases hlk : l.1 < k
          · exact h3 l b hlk hb1
          · refine h1 l b (lv_lt (by rw [hb1]; unfold rSym; omega) ?_)
            have hd5 : LocE.bd5 k rS s = rS := by unfold LocE.bd5; rw [if_pos hsk]
            rw [hd5] at hl
            have : l.1 ≠ b.1 := fun e => hlb (Fin.ext e)
            rw [hsb]
            unfold symIdx at hl ⊢
            split_ifs at hl ⊢ <;> omega
        · have hd5 : LocE.bd5 k rS s = s := by unfold LocE.bd5; rw [if_neg hsk]
          rw [hd5] at hl
          refine h1 l b (lv_lt hbr ?_)
          have hne : symIdx k rS l.1 ≠ symIdx k rS b.1 := fun e => hlb (Fin.ext (by
            have := congrArg (symIdxInv k rS) e
            rwa [symIdxInv_symIdx, symIdxInv_symIdx] at this))
          omega
    have h0 : redP P (κ.1 (Pi.single b 1) l - (Pi.single b 1 : Sp E n) l) = 0 := by
      rw [reduction_sub ha hsg]
      have e1 : redP P (κ.1 (Pi.single b 1) l) = redMat κ l b := rfl
      have e2 : redP P ((Pi.single b 1 : Sp E n) l) = (Pi.single b 1 : Fin n → 𝓞 E ⧸ P.asIdeal) l := by
        by_cases h : l = b
        · subst h; simpa using reduction_one₂
        · simpa [h] using reduction_zero
      rw [e1, e2, key, sub_self]
    have := hd _ (intAt_sub ha hsg) h0
    convert this using 1
    ring
  · rw [zpow_zero, inv_one, one_mul]
    exact intAt_sub ha hsg
end Local
end GlobalTheory.Mem.LastGrp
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LastGrp
open GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ}
theorem solution (hd : ∀ a : E, IntAt P a → redP P a = 0 → IntAt P (a / (qOf P : E))) {k rS t c : ℕ} (hc : c = 0)
    (hn : rSym k rS ≤ n) (κ : GLint E n P)
    (h1 : ∀ x y : Fin n, lvSym k rS t y.1 < lvSym k rS t x.1 → redMat κ x y = 0)
    (h1' : ∀ x y : Fin n, lvSym k rS t y.1 < lvSym k rS t x.1 → redMat κ⁻¹ x y = 0)
    (h2 : ∀ x : Fin n, x.1 < rSym k rS → redMat κ x x = 1)
    (h3 : ∀ x y : Fin n, x.1 < k → y.1 = k + rS → redMat κ x y = 0) :
    GlobalTheory.CongLevel.extE c κ.1 ∈ LocE.JGsym P (qOf P) k rS (rSym k rS) t n c := by
  subst hc
  exact mem_JGsym0 hd hn κ h1 h1' h2 h3
