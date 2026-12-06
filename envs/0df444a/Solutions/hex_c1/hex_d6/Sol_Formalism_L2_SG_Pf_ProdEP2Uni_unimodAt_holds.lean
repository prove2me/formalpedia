-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.unimodAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:27:27.971397+00:00
-- url     : https://prove2.me/submissions/5f7e727d-9e5b-48a1-b7c1-a42e9550406a

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_35.hex_d8.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_mem_KP
import Theorems.hex_a7.hex_c9.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_idxRatio_norm
import Theorems.hex_dd.hex_45.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_isClosed_StP
import Theorems.hex_20.hex_7a.Thm_Formalism_L2_SG_Pf_ProdEP2Core_cj_self
import Theorems.hex_a2.hex_35.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_R_compact
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution (w : Point D.host.E (D.R.rS + 1)) : UnimodAt M δ u u' (p := p) w := by
  haveI := (D.s.atP p).lf
  haveI := (D.s.atP p).char0
  have hRc := R_compact (M p)
  intro s hs
  have hAg : Ag M δ u u' (p := p) w = KP M p ⊓ StP M δ u u' w p := by
    ext x
    rw [Ag, Subgroup.mem_map, Subgroup.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(mem_KP M).2 hy, y.2⟩
    · rintro ⟨hK, hS⟩
      exact ⟨⟨x, hS⟩, hK, rfl⟩
  rw [hAg]
  exact idxRatio_norm M hRc _ (isClosed_StP M δ u u' w) s hs.1 hs.2.1 (cj_self hs)
end Formalism.L2.SG.Pf.ProdEP2Uni
