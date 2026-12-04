-- Prove2me | solution 1 for Formalism.L2.Col.torsionScalar_fixes_decoration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:35:37.655454+00:00
-- url     : https://prove2.me/submissions/367f61ec-0639-422e-9ccd-5bd53f9e0d34

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_04.hex_03.Thm_Formalism_L2_Col_torsionScalar_symm_apply
import Theorems.hex_0c.hex_36.Thm_Formalism_L2_Col_torsionLevelElement_scalar_val
import Theorems.hex_83.hex_8f.Thm_Formalism_L2_Col_nz_exists_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {n : ℕ}
    {SG : Finset (HeightOneSpectrum (𝓞 E))} (ζ : NumberField.Units.torsion E) (d : DecoSet E n ∅ SG) :
    ((v0sc hconj n ζ, v0kG n SG ∅ 0 ζ) : UF E n × GLG E n SG) • d = d := by
  obtain ⟨z', hz'1, -⟩ := nz_exists_inv (torsion_normOne hconj ζ)
  set z : 𝓞 E := ((ζ : (𝓞 E)ˣ) : 𝓞 E) with hz
  have hzz : z * z' = 1 := by rw [mul_comm]; exact hz'1
  have hsymm := torsionScalar_symm_apply hconj n ζ hz'1
  apply Subtype.ext
  show d.1.act (v0sc hconj n ζ).1 (v0kG n SG ∅ 0 ζ) = d.1
  ext1
  · show gmap _ d.1.N = d.1.N
    ext x
    rw [mem_gmap, hsymm]
    constructor
    · intro h
      have := d.1.N.smul_mem z h
      rwa [smul_smul, hzz, one_smul] at this
    · intro h
      exact d.1.N.smul_mem z' h
  · funext P
    exact (Finset.notMem_empty P.1 P.2).elim
  · funext w x
    show (v0kG n SG ∅ 0 ζ w).1.mulVec (d.1.be w ((v0sc hconj n ζ).1.symm x)) = d.1.be w x
    rw [hsymm, torsionLevelElement_scalar_val]
    by_cases hx : x ∈ d.1.at w.1
    · rw [d.2.be_smul w z' x hx]
      funext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, hzz, map_one, one_mul]
    · have hx' : z' • x ∉ d.1.at w.1 := fun h => hx (by
        have := (d.1.at w.1).smul_mem z h
        rwa [smul_smul, hzz, one_smul] at this)
      rw [d.2.be_off w _ hx', d.2.be_off w x hx, Matrix.mulVec_zero]
end Formalism.L2.Col
