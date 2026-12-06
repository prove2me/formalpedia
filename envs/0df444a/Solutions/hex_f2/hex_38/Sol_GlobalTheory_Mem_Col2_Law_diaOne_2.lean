-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.Law.diaOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:32.960977+00:00
-- url     : https://prove2.me/submissions/281b51e2-2f0a-4e07-abe9-da10ae476098

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_ff.hex_ab.Thm_GlobalTheory_Mem_Col2_Law_tr_one
import Theorems.hex_7d.hex_5b.Thm_GlobalTheory_Mem_Col2_Law_cl_rep
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_fc.Thm_Formalism_L2_Col_DecoSet_dia_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Law
open Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
namespace GlobalTheory.Mem.Col2.Law
theorem _root_.solution (h : J.Ok) : J.LawDiaOne emb σ := by
  intro P
  ext1 φ
  funext c
  show (I.S 0).trTo emb σ c.1 ((J.A 0).dia c.1 P 1 ((I.S 0).rep c))
    (φ ((I.S 0).cl c.1 ((J.A 0).dia c.1 P 1 ((I.S 0).rep c)))) = φ c
  rw [(h.lev 0).dia_one, cl_rep]
  have h1 := (I.S 0).mv_smul c.1 ((I.S 0).rep c)
  obtain ⟨b, q⟩ := c
  have h2 : (I.S 0).mv b ((I.S 0).rp b q) • (I.S 0).rp b (Quotient.mk _ ((I.S 0).rp b q)) = (I.S 0).rp b q := h1
  rw [(I.S 0).rp_spec] at h2
  have h3 := h.free0 b _ _ h2
  show (I.S 0).tr emb σ b ((I.S 0).mv b ((I.S 0).rp b q)) _ = _
  rw [h3, tr_one]
end GlobalTheory.Mem.Col2.Law
