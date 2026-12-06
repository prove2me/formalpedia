-- Prove2me | solution 2 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.hecke_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:16.307592+00:00
-- url     : https://prove2.me/submissions/ba444652-bbed-46d6-84eb-fde37a018778

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan
import Theorems.hex_2d.hex_53.Thm_GlobalTheory_WeylGL_dosetInd_congr
import Theorems.hex_ed.hex_3f.Thm_GlobalTheory_WeylGL_mem_of_supp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution {m : ℕ} {ϖ : Cv v} (hu : IsUnifV K v ϖ) (h0 : ϖ ≠ 0)
    {f : GL (Fin m) (Cv v) → ℂ} (hf : f ∈ Hecke ℂ (KGL v m)) :
    ∃ (I : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℂ),
      f = ∑ e ∈ I, a e • dosetInd ℂ (KGL v m) (tor h0 e) := by
  have : f ∈ Submodule.span ℂ (Set.range fun e : Fin m → ℤ => dosetInd ℂ (KGL v m) (tor h0 e)) :=
    mem_of_supp _ hf fun g _ => by
      obtain ⟨a, -, hg⟩ := cartan h0 hu g
      rw [dosetInd_congr hg]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact ⟨a.support, a, ha.symm⟩
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
