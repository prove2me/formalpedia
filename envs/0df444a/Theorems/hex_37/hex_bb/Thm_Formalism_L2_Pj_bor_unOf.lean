-- Prove2me | Theorems.hex_37.hex_bb.Thm_Formalism_L2_Pj_bor_unOf
-- name    : Formalism.L2.Pj.bor_unOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:46:11.934576+00:00
-- url     : https://prove2.me/theorems/37bbf096-54db-5c0a-9a6a-df8877ad6585
-- title:
--   Pj: bor un Of
-- statement:
--   The Pj construction uses the bor un Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L187-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L187-L217

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {g : ℕ}
  {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
  {M : ModelsOf F r}
  (hTE : ExpTan e F) (hEL : ExpLin e F) (hLE : LieEig e F) (hP : PerAt e F M) (s : GenSec e F M)
  (hs : IsGenSec e F M s)

theorem Formalism.L2.Pj.bor_unOf (hEU : ExpUniq e F) (hPB : PerBor e F M) (hW : WtBor e F M)
    (hB : ∀ k (x : (M.X k).dom) b (_hb : b ∈ Bor (M.X k).Ψ r) (h : rmul x.1 b ∈ (M.X k).dom),
      ∃ t0 : (CAt σ)ˣ, toC (t0 : CAt σ) ^ 2 = bdet (M.X k) b ∧
        SClause (t0 : CAt σ) (unOf e F M hTE hEL hLE hP s hs k x) (unOf e F M hTE hEL hLE hP s hs k ⟨_, h⟩))
    (k : Fin F.n) (x : (M.X k).dom) (b : Frame (M.X k).Ψ r) (hb : b ∈ Bor (M.X k).Ψ r)
    (h : rmul x.1 b ∈ (M.X k).dom) :
    ∃ t : Ix Dw → (CAt σ)ˣ, FrBor t (unOf e F M hTE hEL hLE hP s hs k x) (unOf e F M hTE hEL hLE hP s hs k ⟨_, h⟩) ∧
      ∀ a n, Dom a n → toC (wchar (ex Dw a n) t) =
        bchar (laU (unfOf e F M (unOf e F M hTE hEL hLE hP s hs)) a n k) b := by sorry
