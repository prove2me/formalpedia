-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_rowsN_buDefQ_96f4205ce075
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:02.908903+00:00
-- url     : https://prove2.me/submissions/0d7beb5a-cc45-4aef-a86c-96e265e9d650

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Theorems.hex_ac.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rowsN_iota_0642f148e806
import Theorems.hex_34.hex_64.Thm_P2M_Formalism_BasicNotions_Examples__NZ_buDefQ_of_c155c2c89675

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {R : Ranks} (LL : Type) [Field LL] [NumberField LL] (embLL : LL →+* ℂ) (P : Rows.Places LL)
    (Tau : Type) [Fintype Tau] (hTau : Fintype.card Tau = R.f) (Dst : ℝ)
    (sha : ℕ → ℕ → ℚ) (hsha : ∀ l e, 0 ≤ sha l e) (cg : ℕ) (hcg : 0 < cg)
    (kb : ∀ j, Tau → Fin (R.sigW j).1 → ℤ) (ks : ∀ j, Tau → Fin (R.sigW j).2 → ℤ)
    (tw : P.Pl → Bool) (htw : ∀ w, tw (P.conj w) = tw w)
    (Word : Type) (cI : Word → Type) [∀ u, Fintype (cI u)] (d Dall d0 : ℕ) (hd : d ≤ Dall)
    (FT : Type) [Fintype FT] [DecidableEq FT] (ft : Fin d → FT) (ft0 : Fin d0 → FT)
    (per : ∀ u : Word, Bool → EuclideanSpace ℂ (cI u) → En d → ℂ)
    (eta : ℕ → P.Pl → ℚ) (heta : ∀ j w, 0 ≤ eta j w) :
    Rows.BuDefQ (rowsN (R := R) LL embLL P Tau hTau Dst sha hsha cg hcg kb ks tw htw Word cI d Dall d0 hd FT ft ft0
      per eta heta) := by
  refine buDefQ_of _ rfl ?_ ?_
  · rw [rowsN_iota]; exact Function.bijective_id
  · intro u φ F
    rw [rowsN_iota]; rfl
end Formalism.BasicNotions.Examples₂.NZ
