-- Prove2me | Theorems.hex_1c.hex_07.Thm_WeilConjectures_Etale_Cech_ext_subsingleton_of_cechAcyclic
-- name    : WeilConjectures.Etale.Cech.ext_subsingleton_of_cechAcyclic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:05:05.152471+00:00
-- url     : https://prove2.me/theorems/1c07b683-5fa6-5e2a-85f9-fce4c0f8792c
-- title:
--   Čech-acyclic sheaves are acyclic when Čech-acyclic embeddings exist
-- statement:
--   Given Cartan data $D$ in which every sheaf embeds into a Čech-acyclic one, every Čech-acyclic sheaf $F$ satisfies $\operatorname{Ext}^{p+1}(\mathbb Z[U],F)=0$ for $U$ in the base class.
-- source:
--   H. Cartan's lemma; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Cech
open CategoryTheory CategoryTheory.Limits Opposite Abelian
universe u
variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
variable (J : GrothendieckTopology C)
variable {J}
variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
variable (D : CartanData J)
variable {D}

theorem WeilConjectures.Etale.Cech.ext_subsingleton_of_cechAcyclic (hemb : HasCechAcyclicEmbedding D) (p : ℕ) :
    ∀ F : Sheaf J AddCommGrpCat.{u + 1}, CechAcyclicFor D F →
      ∀ U ∈ D.𝔅, Subsingleton (Ext (freeSheaf J U) F (p + 1)) := by sorry
