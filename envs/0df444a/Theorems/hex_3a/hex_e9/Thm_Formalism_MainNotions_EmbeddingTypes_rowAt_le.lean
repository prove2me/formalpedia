-- Prove2me | Theorems.hex_3a.hex_e9.Thm_Formalism_MainNotions_EmbeddingTypes_rowAt_le
-- name    : Formalism.MainNotions.EmbeddingTypes.rowAt_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:46:44.115801+00:00
-- url     : https://prove2.me/theorems/3ae9bd10-30ed-5a9b-86f5-7080f7551702
-- title:
--   Embedding Types: row At le
-- statement:
--   The Embedding Types construction uses the row At le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L592-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L592-L613

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (L : LocTheory)
  (nbr : Br.NBr N) (i : N.Loc) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
  (w : HeightOneSpectrum (𝓞 H.E)) (hw : w ∈ placesOver H.E (N.l i))

theorem Formalism.MainNotions.EmbeddingTypes.rowAt_le (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (e' n m c0 : ℕ)
    (hLift : LiftAt (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw)
      (fun x : N.X i => ⇑(Br.loc nbr i w hw (rDuO N i r x))) e')
    (hrk : finrank (Br.LL nbr i w hw)
      (FiniteCohomology (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π)))) ≤ n * m)
    (lenH0 : ℕ∞)
    (hH1f : lenModPow (Br.PD L nbr i w hw) (Br.locLat nbr i w hw (T2O N i ρ π)) e' ≤
      (e' : ℕ∞) * (finrank (Br.LL nbr i w hw)
        (FiniteCohomology (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π)))) : ℕ∞) *
        lenOl (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw) + lenH0)
    (hH0 : lenH0 ≤ (R.r : ℕ∞) * (c0 : ℕ∞) * lenOl (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw))
    (hfin : lenOl (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw) ≠ ⊤) :
    RowAt (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw)
      (fun x : N.X i => ⇑(Br.loc nbr i w hw (rDuO N i r x))) ⇑(Br.loc nbr i w hw (T2O N i ρ π))
      ((n : ℚ) * (m : ℚ) * (e' : ℚ) + (R.r : ℚ) * (c0 : ℚ)) := by sorry
