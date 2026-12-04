-- Prove2me | Theorems.hex_00.hex_4e.Thm_Formalism_L2_Pj_mem_genRg_of
-- name    : Formalism.L2.Pj.mem_genRg_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:28:21.192461+00:00
-- url     : https://prove2.me/theorems/004ef8f6-0382-5231-acc7-acd36676e28e
-- title:
--   Pj: mem gen Rg of
-- statement:
--   The Pj construction uses the mem gen Rg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenDense.lean#L92-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenDense.lean#L92-L267

import Definitions.hex_85.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieRecog
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.T0 Filter Topology
variable {D : D7} {T : Top D}
set_option maxHeartbeats 1600000

theorem Formalism.L2.Pj.mem_genRg_of (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z))
    {κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp} (hκ : KappaTie j hG κ) (hd : DTie h j hG d)
    (Z : Comp (T.Q.Xo j) T.Q.c)
    (hbir : ∀ a : Om Z, ∃ (G : WTZ D.host.E) (f p : AC Z), f ∈ (rdData1 h hj hG d hκ hd Z).Rg ∧ p ∈ (rdData1 h hj hG d hκ hd Z).Rg ∧
      f ∈ AG Z G ∧ p ∈ AG Z G ∧ p ≠ 0 ∧ p ∈ Algebra.adjoin T.Q.c.F (Set.range fun i => d.w i Z) ∧
      a = ratio (Ω := Om Z) f p)
    {x : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r} (hx : x ∈ ((T.U j T.σ₀).X (κ Z)).dom)
    (hgood : ∀ (g : AC Z) (hg : g ∈ (rdData1 h hj hG d hκ hd Z).Rg), g ≠ 0 → ∀ G ∈ (rdData1 h hj hG d hκ hd Z).WE, g ∈ AG Z G → (rdData1 h hj hG d hκ hd Z).rd ⟨g, hg⟩ x ≠ 0) :
    x ∈ genRg (rdData1 h hj hG d hκ hd Z) := by sorry
