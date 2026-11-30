-- Prove2me | Theorems.hex_1a.hex_c3.Thm_StudentTeacher976_Adaptivity_uniform_known_teacher_finite_dictionary_program
-- name    : StudentTeacher976.Adaptivity.uniform_known_teacher_finite_dictionary_program
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:35:53.739532+00:00
-- url     : https://prove2.me/theorems/1ac3e901-73f3-5c80-91b6-ff67610cd06a
-- title:
--   One uniform known-witness teacher program for explicit finite dictionaries
-- statement:
--   Fix a hierarchy level $i$, a language $L$, and an exact-length witness presentation $W$ with verifier in $\Delta_{i+1}^p$. There is one uniform word function $F\in\mathrm{FP}^{\Sigma_i^p}$ for every input tuple $X$, target $x$, candidate batch $B$, and explicitly supplied finite dictionary $D$ of word–witness pairs. Let $w_D(a)$ be the value of the first dictionary entry with key $a$, or the empty word if absent. On their encoded input,
--
--   $$F(\langle X,x,B,D\rangle)=\langle[b],\operatorname{encodeOption}(\operatorname{KnownTeacher}_W(X,x,w_D,B))\rangle$$
--
--   for some Boolean $b$. A true bit always implies $x\in L$. If $x\in X$, that bit is true exactly when some current candidate row contains a valid witness for $x$ at its designated coordinate.
--
--   The optional teacher reply is encoded as an empty tuple when absent and a singleton containing the full encoded reply when present, so absence remains distinct from an empty witness. The dictionary may be partial or contain repeated keys; its first entry determines lookup. The program describes the known-witness routine on that supplied data. Its running time is polynomial in the whole explicit encoded input, and one program is chosen before all tuple, batch and dictionary sizes.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform computation, Section3.1 pp20–21 known-witness setup and Algorithm1 acceptance and simulated responses. Uniform finite-dictionary implementation of the published knownTeacher and target-witness test.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceSemantic (knownTeacher)
open StudentTeacher976.Adaptivity.AdviceRecognizer (HasWitness)

theorem StudentTeacher976.Adaptivity.uniform_known_teacher_finite_dictionary_program (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ F : Word → Word, InFP i F ∧ ∀ (X : List Word) (x : Word)
      (B : List (List Word)) (D : List (Word × Word)), ∃ b : Bool,
      F (tup [tup X,x,tup (B.map tup),tup (D.map fun p => tup [p.1,p.2])]) =
        tup [[b],(knownTeacher W X x
          (fun a => ((D.find? fun p => p.1==a).map Prod.snd).getD []) B).elim
            (tup []) (fun z => tup [encodeReply z])] ∧
      (b=true → x∈L) ∧
      (x∈X → (b=true ↔ HasWitness W X x B)) := by sorry
